"""Generate the screening ledger from the Lean inventory, with explicit review overrides."""
from pathlib import Path
from collections import Counter
import re, csv
from functools import lru_cache

review = {
'LeanSolid.Elastostatics.BoundaryResponse.existsUnique_solution': ('B','指定提升，要求完备子空间及其上强制性'),
'LeanSolid.Elastostatics.Sobolev.Domain.existsUnique_solution': ('C','三维有界开集，闭包连续正定 Lamé，给定域图提升，变分零迹'),
'dn_apply': ('B','给定子空间强制性与一个解，计算商迹上的虚功'),
'alessandrini_of_dn_eq': ('B','两套强制性、第二形式对称、两解及 DN 相等，推出虚功相等'),
'dn_transport': ('B','两侧强制性、保持零迹子空间及能量配对的线性等价'),
'flux_eq_cutoff': ('B','已给 Gauss 通量结构和截断，夹杂外 C¹ 无散通量'),
'boundaryBettiInteraction': ('B','输入 BoundaryFlux 与 WeakStaticField，夹杂外正则性另给'),
'classicalBettiInteraction': ('B','输入轴向截面与弱平衡场，截面实现通量'),
'surfaceBettiInteraction': ('B','输入弱场、外部光滑性及面积通量条件'),
'integral_reciprocal_test': ('B','在给定弱场和光滑平衡背景场下作互易测试'),
'coercive_of_strain_lower': ('B','给定双线性型应变下界，有界域 H10 上的强制性由库内导出'),
'existsUnique_weakSolution_of_strain_lower': ('B','双线性型的应变下界作为输入，连续载荷'),
'variableLame_work_eq_of_dn_eq': ('B','两组变系数形式在指定完备子空间上均要求强制性，并输入 DN 相等'),

'exists_cartesian_displacement_of_compatible_operator': ('C','任意维星形开域，输入环境 C²、自伴及二阶相容方程'),
'eq_rigid_of_strainField_eq_zero': ('A','连通开域、域内 C² 和零应变推出经典刚体运动，不包含弱刚性'),
'tendsto_minimum_largeBalls': ('B','输入全空间极小点和大球上最终极小的函数族，仅证明极小值收敛'),

'rectangleDiv_sq_le': ('C','二维图上散度平方范数至多为对称梯度平方范数两倍，无边界输入'),
'existsUnique_rectangle_positive_energy': ('C','底固顶载矩形，μ > 0、λ + μ > 0，含负 λ。使用已证的二维散度估计与 Korn'),
'existsUnique_embeddedRectangle_positive_energy': ('C','上述正能量范围，经等距映射搬到域图嵌入像'),
'existsUnique_bottomTraceZeroRectangle_positive_energy': ('C','正能量范围，底迹核全空间、顶边 L² 牵引与任意连续体载荷'),

'localHamiltonianFlow_volume_image': ('B','输入联合 C² 局部流及在可测区域上的单射性。行列式演化已推得，ODE 构造未给出'),
'hamiltonianFlow_volume_image': ('B','外给导数与 Jacobi 方程。另见局部流版本'),
'hamiltonianFlow_volume_image_of_jacobian_equation': ('B','输入 Jacobian 演化方程'),
'phaseDivergence_hamiltonianVectorField': ('A','有限维正则坐标，C² 导出混合偏导交换，结论仅为散度零'),
'saintVenant_sufficient_of_starConvex': ('C','星形开域，全局 C² 对称应变，未推至任意单连通域或弱导数'),
'exists_displacement_of_cartesian_compatibility': ('C','任意维星形开域，环境 C² 对称场，逐点相容性'),
'betti': ('D','给定对称双线性型和两组弱解，未在本条指定体和边界'),
'clapeyron': ('D','以弱平衡代入自身试验函数，二次能量框架'),
'inhomogeneousInclusion': ('C','三维椭球，内外常 Lamé、对称远场和转变应变'),
'uniformInterior': ('C','三维椭球全空间 Fourier 平衡，常 Lamé 与对称本征应变'),
'angularEshelby_apply_eq_semiaxis': ('C','椭球半轴与角积分表达的对应'),
'rivlin_simpleShear_nominalStress': ('C','指定不可压简单剪切及压力参数，名义应力'),
'rivlin_simpleShear_cauchyStress': ('C','指定简单剪切与压力选取，Cauchy 应力'),
'biot_quartic_of_positiveWavenumber_profile': ('C','平面应变、正波数、四阶剖面导数、衰减及非零模态'),
'four_le_card_of_planar_formClosure': ('C','平面接触力旋量的一阶正张成下界'),
'seven_le_card_of_spatial_formClosure': ('C','空间接触力旋量的一阶正张成下界'),
'existsUnique_embeddedRectangleWeakSolution': ('C','二维矩形嵌入的底固子空间、顶边 L² 牵引、μ 正且 λ 非负'),
'embeddedBottomFixedSpace_eq_ker_domainBottomTrace': ('C','矩形底边截断逼近，证明嵌入像等于底迹核'),
'variableLameForm_coercive': ('B','输入应变场能量统一下界，三维可另用点态裕度'),

'no_real_mode': ('B','输入所有实参数下声学二次型正性，未从一般材料张量推出'),
'existsUnique_mixed_of_korn': ('B','输入完备变分空间、Korn 常数和连续迹。λ ≥ 0，μ > 0'),
'existsUnique_of_korn': ('B','输入 Korn 和全应变空间正性。另见全夹持、矩形实例'),
'elasticForm_isCoercive': ('B','需外部 Korn 及全空间刚度正性'),
'existsUnique_weakSolution': ('B','连续双线性型的强制性由调用者提供'),
'existsUnique_lame': ('B','任意应变与散度算子，调用者给定能量下界'),
'coefficients_equal_of_euclidean_uniqueness': ('B','huniq 是欧氏 DN 逆唯一性。只转移坐标，不独立证明逆问题'),
'fourierRegion_strain_jump': ('B','三维。输入两侧导数、切锥条件和 Green 迹数据'),
'existsUnique_stiffness_clamped': ('C','任意正维有界集，全夹持，连续线性刚度对称场上一致正，Korn 已证'),
'elasticForm_coercive_slab': ('C','任意维单方向有界，全夹持，对称场材料下界，显式强制常数'),
'strainH_lower_slab': ('C','单方向有界，全夹持图闭包，已从 Korn 与 Poincaré 推出'),
'bottomFixed_korn': ('C','二维正宽高矩形，底边固定。二阶 Korn、紧性与核均库内给出'),
'existsUnique_rectangle_stiffness': ('C','二维底固矩形，顶边 L² 牵引，连续体载荷。对称场上一致正，迹与 Korn 已证'),
'existsUnique_bottomTraceZeroRectangleWeakSolution': ('C','底迹核等同试验闭包，二维矩形 Lamé 混合边界'),
'existsUnique_rectangle_weak_solution': ('C','二维底边固定、顶边牵引，μ > 0、λ ≥ 0，库内紧性与 Korn'),
'existsUnique_clamped': ('C','任意正维有界集，常 Lamé 全夹持，L² 体力'),
'existsUnique_weak': ('C','任意正维有界集，常 Lamé 全夹持，连续载荷'),
'existsUnique_dirichlet': ('C','指定图空间提升，常 Lamé，全 Dirichlet，未从边界函数构造提升'),
'existsUnique_variableDirichlet': ('B','要求全夹持空间上应变能下界，另有三维正裕度实例'),
'existsUnique_variableDirichlet_of_ae_margin': ('C','三维变 Lamé，几乎处处统一正裕度，指定提升'),
'existsUnique_bodyDirichlet': ('C','三维有界开集，闭包连续变 Lamé，指定图提升'),
'cea': ('B','给定强制性、有界性与近似解条件，未构造离散空间或网格误差率'),
}
def grade(m,n,t):
    k=n.split('.')[-1]
    if n in review:return review[n]
    if k in review:return review[k]
    if m.endswith('.Noether'):return 'D','抽象作用量、对称性或守恒流，具体力学系统另需实例化'
    if re.search(r'PressurizedCylinder|Hyperelasticity.Applications|PrincipalStretches|Hyperelasticity.Tangent|Ellipticity|StressCriteria|CartesianCompatibility|LinearElasticity.Compatibility|WholeSpaceGradient|PatchTransport',m) or re.search(r'biot|affine_|uniformDilation|saintVenant|mooneyRivlin|ogden',k):
        return 'C','指定材料、几何或运动族，具体假设见声明'
    if k=='existsUnique_euclideanSolution':return 'C','欧氏坐标下三维变 Lamé 图空间解，坐标等距搬运'
    if k=='dn_eq_iff_euclideanDN_eq':return 'C','在三维图商迹上搬运 DN 等式，未断言由响应反演材料'
    if '.Eshelby.BoundaryFlux ' in t or '.Eshelby.WeakStaticField ' in t:
        return 'B','需外给 Gauss 通量接口或已满足弱平衡与梯度关系的场，未在本条构造'
    if '.BiotFourierProblem ' in t:
        return 'C','平面应变，结构包含可积性、切片控制、深度导数、体方程、边界与衰减'
    if 'Rectangle' in m:return 'C','二维矩形或其试验场与边迹，不能外推至一般 Lipschitz 域'
    if 'Eshelby' in m:
        for pattern,reason in [
            ('MultipleInclusions|Dilute','多椭球或稀释极限，注意分离条件与材料裕度'),
            ('Spheroid|Spherical|Cavity|RigidInclusion','指定形状或空穴、刚性极限'),
            ('Fourier|Schwartz|Gaussian','Fourier、Schwartz 或高斯正则化步骤，须核实空间、可积性和频域输入'),
            ('Kelvin|Jump|Exterior','Kelvin 核或界面场，须区别内外极限与边界上的逐点陈述'),
            ('Plate|Thin','薄层或薄板参数族，渐近结论受尺度与轮廓限制'),
            ('Ellipsoid|Angular|Axis|Semiaxis|Triaxial','椭球、角积分或主轴系数，不能推出任意夹杂内部均匀性'),
            ('Region|Enclosing|Section','区域场、截面积分或包围面工作，具体区域可比椭球更一般')]:
            if re.search(pattern,m):return 'C',reason
        return 'C','夹杂问题或其辅助计算，见签名中的维数、区域和核限制'
    if 'IsCoercive' in t and '→ IsCoercive' not in t and not k.endswith('coercive'):return 'B','输入强制性，需另行核实物理空间与材料'
    if k in ['coercive_of_strain_lower','existsUnique_weakSolution_of_strain_lower']:return 'B','要求双线性型的应变下界'
    if 'DomainElasticity' in m or 'EuclideanEnergy' in m or 'VariableLamé' in m:return 'C','Lamé 模型或坐标实现。商迹不保证经典边界迹'
    if re.search(r'BoundaryResponse|TraceTransport|Galerkin|ComplementaryEnergy|ElasticForm|Elastostatics\.(Theorems|Corollaries|Eigenstrain)$',m):return 'D','抽象变分或商空间，单项未指定域与材料实现'
    if re.search(r'RigidBody|AntiPlane|\.Plane\.|Examples|Anisotropic|Spherical|Polar|Cylindrical|Radial\.|BoxFlux|FixedFace|Tetrahedron|Pillbox|Seepage|OpenChannel|Mohr|Geotechnical|InviscidFlow|NewtonianFluid|Hydrostatics|BoundaryLayer|Biot|RodImpact|Rivlin|NeoHookean|EnergyModels|Uniaxial|Lame|Cubic|Viscoelastic|Thermoelastic|Composites|Waves',m):
        return 'C','指定构型、材料、运动或载荷模型，具体限制见声明'
    if re.search(r'\b(?:Fin|Vector|Tensor|Matrix|EuclideanSpace ℝ \(Fin) [123]\b|[Ll]ame|[Ii]sotropic|[Hh]ooke|[Nn]eoHookean',t+' '+k):
        return 'C','固定维数、分量或材料特化，须按签名区分'
    if re.search(r'\.Sobolev\.(Existence|Dirichlet)|\.Korn\.',m):return 'C','Lamé、支集或边界约束下的推导，见签名'
    if re.search(r'\.Math\.|\.Noether\.|AnalyticalMechanics',m):return 'D','数学工具或变分框架，物理解释由实例提供'
    if re.search(r'voigt|engineeringstrain|matrixposdef',k,re.I):return 'C','三维工程 Voigt 分量及特定对称性'
    if m.endswith('.LinearElasticity.Kinematics') or k=='energy_coercive':return 'C','常 Lamé 模型，不能据此声称一般线性刚度'
    if k.startswith(('constant_reference','hasDerivAt_affine','deformationGradient_affine')):return 'C','常场或仿射测试族'
    if m.endswith('.DomainGraph') or m.endswith('.EuclideanCoordinates'):return 'A','仅为域上图闭包、商迹与坐标操作，未断言存在边界函数迹'
    if m.endswith('.H10') or m.endswith('.Variational'):return 'A','仅为 L² 图、紧支试验场或其闭包上的运算，不能移用至自由边界'
    if '.Constitutive.' in m:return 'A','仅就该本构代数或微分关系，不含全局边值问题解的存在'
    if '.ContinuumMechanics.' in m:return 'A','仅就所述局部运动学、平衡或换元命题，场和正则性由签名指定'
    return 'A','仅按该局部数学命题初筛，需复核隐含定义与物理预期'

@lru_cache(None)
def source(p):
    return Path(p).read_text(encoding='utf8').splitlines()
def details(p,i):
    lines=source(p)
    pre='\n'.join(lines[max(0,i-35):i-1]).rstrip()
    doc=pre.rsplit('/--',1)[-1] if '/--' in pre else ''
    if not doc.endswith('-/') or doc.count('-/')!=1:doc=''
    post='\n'.join(lines[i-1:i+100])
    sig=re.split(r'\s:=\s*(?:by\b|\n)|\n\n',post,1)[0]
    return ' '.join(doc[:-2].split()),' '.join(sig.split())

def main():
    rows=[]
    for line in Path('.lake/after.tsv').read_text(encoding='utf8').splitlines():
        if not line.startswith('ROW\t'):continue
        _,m,i,n,t=line.split('\t',4)
        p=m.replace('.','/')+'.lean'
        doc,sig=details(p,int(i))
        level,why=grade(m,n,t)
        scope='私有' if n.startswith('_private.') else '公开'
        if not re.search(r'\b(theorem|lemma)\b',sig[:75]) and not sig.startswith('instance'):
            level,why='D','结构命题字段，只能提取已给出的条件。'+why
        rows.append([scope,p,int(i),n,level,why,doc or n.split('.')[-1],' '.join(t.split()),sig,
                     '已核范围' if n in review or n.split('.')[-1] in review else '待逐条比对' if doc else '无紧邻说明或未抽取'])
    for p in Path('LandmarkResults').rglob('*.lean'):
        for i,l in enumerate(source(p),1):
            if match:=re.match(r'(?:theorem|lemma) (\S+)',l):
                doc,sig=details(p,i)
                rows.append(['原型',p.as_posix(),i,'LeanSolid.NoetherPrototype.'+match[1],
                    'C' if p.stem=='FirstOrderPrototype' else 'D','一维一阶原型' if p.stem=='FirstOrderPrototype' else '变分恒等式，未实例化具体材料',doc or match[1],sig,sig,'独立文件'])
    p=Path('website/Demos/JIntegralDemo.lean')
    for i,l in enumerate(source(p),1):
        if match:=re.match(r'(private )?theorem (\S+)',l):
            doc,sig=details(p,i)
            rows.append(['演示私有' if match[1] else '演示公开',p.as_posix(),i,match[2],
                         'C','二维通量工具或 Lamé 算例。闭曲线主结果需凸开域、全平面 C² 位移与域内平衡',
                         doc or match[2],sig,sig,'独立文件'])
    with Path('docs/AUDIT.csv').open('w',encoding='utf-8-sig',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['类别','范围','文件','行','名称','初筛','依据与缺口','就近说明或原名','Lean 类型或原型源码','源码开头','说明比对'])
        for r in sorted(rows):
            kind='定理或引理' if re.search(r'\b(theorem|lemma)\b',r[8][:75]) else '实例' if r[8].startswith('instance') else '结构字段'
            w.writerow([kind,*r])
    for scope in ('公开','私有','原型','演示公开','演示私有'):
        print(scope,Counter(r[4] for r in rows if r[0]==scope))
    print(Counter(r[-1] for r in rows))

if __name__=='__main__':
    main()
