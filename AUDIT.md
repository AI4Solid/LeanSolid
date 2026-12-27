# LeanSolid 数学范围与证明依赖审计

下列清单记录当时的代码及人工审查结论，含后来撤下的模块。当前在库声明请查阅[定理索引](https://ai4solid.github.io/LeanSolid/TheoremExplorer/)。

## 2026-12-13 边界分析增补

主库 `lake build`、`tests/imports/Betti.lean`、`tests/imports/Stiffness.lean` 均通过。当前主库统计为 3,851 个声明、2,856 个定理，逐名打印检查了 2,522 个公开定理的传递公理。`scripts/AuditPremises.lean` 扫描了 2,856 项，未报告直接重复前提或等式两边语法相同的情形。这项检查无法排除所有语义循环。

独立适配器的 [联合导入检查](Adapters/PDEAtlas/CheckInventory.lean) 覆盖 28 个实现模块，核查 175 个有源码位置的声明，其中 93 个定理。两套统计分开计算。允许的公理为 `propext`、`Classical.choice` 和 `Quot.sound`。

一般有界 Lipschitz 图域上的几何、Gauss–Green、连续迹和 Betti 已在[独立适配器](docs/BoundaryIntegration.md)中实现。混合边界测试函数稠密性要求闭的位移部分及交界邻域体积二次上界。其空间是限制迹的核。两组应力需有全空间 C¹ 代表，满足域内平衡、对称性、给定部分的面力条件及材料本构关系。互等证明没有给出一般域 Korn 不等式或解的存在唯一性。

下方 12 月 12 日的 CSV、分级和待办记录保留为历史基线，未对其中的人工分级重新计数。

## 2026-12-12 基线

2026-12-12 · 基线 `ae7ba309b9dd1f3990492420a9563eac3c02887c` · Lean 4.36.0

[逐项清单（CSV）](docs/AUDIT.csv)收录 2,792 项。按用户要求排除 OpenAI-372。主库、独立原型及网站演示分开统计。版本库外的课程材料不在范围内。

**验收状态**　编译、名称与打印类型对比、公开公理检查已完成。数学范围逐条复核尚未完成。主库 61 项有单独的范围判读，其中 A 2、B 27、C 30、D 2。其余 2,713 项为自动初筛，其中 1,777 项抽取了就近说明、936 项没有抽到。独立文件另有 18 项。不要把初筛 A 当作一般性证书，也不能由 E 栏的零推断全库没有隐蔽循环。

## 口径与前后对照

A 按目标问题具备一般性。B 把重要数学输入留给调用者。C 固定了几何、边界、材料、维数或载荷。D 属于抽象工具、条件提取或尚需物理实例。E 记录结论前移、循环或严重误导。一个结果可同时有几类限制，表中只记一个主等级。例如给定 Korn 的一般混合问题归 B，已经证出 Korn 的底固矩形归 C。显式限定的特例本身可以是正确且有用的结果。

| 同一规则初筛 | A | B | C | D | E 已确认 | 总数 |
|---|---:|---:|---:|---:|---:|---:|
| 全账本，修改前 |225|27|2245|286|0|2783|
| 全账本，修改后 |225|27|2254|286|0|2792|
| 主库公开，修改前 |210|26|1943|258|0|2437|
| 主库公开，修改后 |210|26|1952|258|0|2446|
| 其中显式公开 theorem / lemma，修改前 |207|26|1942|234|0|2409|
| 其中显式公开 theorem / lemma，修改后 |207|26|1951|234|0|2418|

主库另有 328 条私有引理。公开统计含 24 个命题字段和 4 个证明型实例，单独筛选 CSV 的“类别”即可排除。字段如 `Particle.mass_pos`、`BiotFourierProblem.decay`、`WeakStaticField.equilibrium` 直接取自结构数据。它们不能作为另外证明了质量正性、衰减或平衡的证据。独立 Noether 原型 12 条，网站 J 积分演示 6 条（含私有 3 条）。

基线由修改前的 Lean 环境导出。以同一套最终规则回算前后等级。旧名称和打印类型全部保留，两个旧 λ ≥ 0 接口改用加强版推导。比较打印类型不会检出所有定义语义变化。九项新证明均仍有边界或模型限制，计入 C。未将原 B 接口降级、删除或改计为已无条件闭合。文档问题另计，确认并修复一组 E 级覆盖范围误述。

## 已经改变的数学范围

| 文件与声明 | 原有范围 | 新增结论及证明依据 | 仍需的条件 |
|---|---|---|---|
| [Stiffness](LeanSolid/Elastostatics/Sobolev/Stiffness.lean) · `strainH_lower_slab` | 有 Lamé 能量下界 | 取 μ = 1/2、λ = 0，得到 ‖εu‖² ≥ ‖u‖² / (2(1+4R²)) | 全夹持试验图闭包，某一坐标绝对值 ≤ R，其他方向可无界 |
| 同上 · `elasticForm_coercive_slab`、`existsUnique_stiffness_clamped` | 抽象刚度定理要求输入 Korn 及整个场空间的正性 | 证明对称梯度落在对称场中。结合上式与材料常数 c，强制常数为 c / (2(1+4R²))。有界集任意正维、任意连续载荷有唯一弱解 | 有界线性场算子，仅在对称场上一致正。允许各向异性和非局部性。没有从给定可测四阶系数自动构造乘子 |
| [RectangleStiffness](LeanSolid/Elastostatics/Sobolev/RectangleStiffness.lean) · `bottomFixed_korn`、`existsUnique_rectangle_stiffness` | 底边固定矩形已有 Lamé 存在性 | 合并二阶 Korn、位移紧性与应变核消失。顶边经已构造的 L² 迹加载，一般有界线性刚度只需在对称场上一致正 | 二维正宽高，底固顶载，无额外侧载项。刚度不要求自伴，不能顺带宣称能量极小 |
| 同上 · `rectangleDiv_sq_le`、`existsUnique_rectangle_positive_energy` | λ ≥ 0、μ > 0 | 对角分量及三角不等式给出 ‖div u‖² ≤ 2‖εu‖²。λ < 0 时乘以负数反向，能量下界为 2(λ+μ)‖εu‖²。与非负分支合并 | μ > 0、λ+μ > 0，二维常 Lamé，未包含临界等号 |
| [RectangleDomainWeak](LeanSolid/Elastostatics/Sobolev/RectangleDomainWeak.lean) · `existsUnique_embeddedRectangle_positive_energy` | 域图嵌入像仅有 λ ≥ 0 接口 | 通过等距等价搬运体载荷、顶边虚功及唯一性 | 同一矩形与正能量范围 |
| [RectangleBoundaryLayer](LeanSolid/Elastostatics/Sobolev/RectangleBoundaryLayer.lean) · `existsUnique_bottomTraceZeroRectangle_positive_energy` | 底迹核仅有 λ ≥ 0 接口 | 使用嵌入像等于底迹核的已证定理，覆盖整个底迹核 | 此处 H¹ 是库内域图闭包 |

## 声明、网站与入口

- **E 级文档问题已修复**。网站原称 “Complete paper coverage”，且解释为原文覆盖率。[Liouville 记录](LandmarkResults/LiouvillePhaseVolume/README.md)实际完成的是登记的有限维相体积命题。局部定理假设联合 C² 的流和目标集合上的单射性，内部推出行列式演化。旧的全局入口还传入 Jacobi 方程。网站与 README 现以登记命题为分母。没有依据把整篇论文算作已形式化。
- 修复 [指标脚本](scripts/update_metrics.py) 对 core-complete 的漏计。当前 7 项为 1 项登记命题完成、1 项核心结果完成、5 项部分完成。旧 README 的 1,883 条证明与实际基线 2,765 不符，新增量只有 9。重新生成首页、地标页和模块关系图。
- 静态导入图从根入口可达 324 个库模块（含根）。仅沿 public import 可达 323 个。`Math.Calculus.Mollifier` 经内部 import 使用。普通 `import LeanSolid` 的环境枚举与模块模式下的公开再导出需要区分。没有改动原公开入口。新增 [导入测试](tests/imports/Stiffness.lean)检查九个名称。
- README、HANDOFF 与地标索引所列本地 Lean 文件路径可解析。路径存在不能证实文档中的全部解释。CSV 的“就近说明”取自源码注释，缺失时退回名称，类型列来自 Lean 打印，可能省略隐式项。独立文件使用源码片段。行号可定位原文。

## 留存缺口和需要的引理

### B · 26 项公开、1 项私有

- **一般混合边界**。`existsUnique_mixed_of_korn` 输入完备子空间、连续迹、Korn 常数。需要从 Lipschitz 边界图册构造局部展平、分片拼接与有界 H¹ 延拓，证明边界测度下的 L² 迹估计及光滑限制的一致性。还要证明部分零迹核的密度、位移紧嵌入、二阶 Korn，以及固定部分在各连通分量上排除刚体运动。单独给出边界非空一般不够。矩形结果使用平直边和网格平均，无法直接搬运。
- **抽象变分**。`existsUnique_weakSolution`、`existsUnique_lame`、`elasticForm_isCoercive`、`existsUnique_of_korn`、`cea` 等仍有强制性或下界输入。新结果只在两种已证明几何机制上解除 Korn 输入。对一般可测材料还需要从点态椭圆性及本质有界性构造 L² 乘子，证明与张量收缩和体积分配对一致。Stroh 的 `no_real_mode` 需要从材料秩一正性推出声学铅笔正性。
- **变系数、响应与逆问题**。三维闭包连续、μ 与 3λ+2μ 严格正的有界开体已有正裕度及强制性推导。一般维下的 `existsUnique_variableDirichlet` 仍传入应变下界。商迹按相差零迹子空间来定义，尚缺与经典边界函数空间的同构和右逆提升。`coefficients_equal_of_euclidean_uniqueness` 使用 huniq，仅把唯一性沿 DN 共轭搬运。
- **夹杂与界面**。`fourierRegion_strain_jump` 需要两侧导数、切锥与 Green 数据。Betti 相互作用族使用给定弱平衡场、截面或 Gauss 通量。需从具体边界正则性推导这些数据。全空间大球极小值极限需要已存在的极小点族。
- **Liouville**。从 Hamiltonian 条件构造局部流并证明光滑依赖、单射性是另一个 ODE 问题。所有初筛 B 项的具体输入见 CSV。

检查了锁定版本的 Mathlib Analysis 源码。`Distribution/Sobolev.lean` 处理 Fourier 型空间，`FunctionalSpaces/SobolevInequality.lean` 给出紧支撑场的不等式。在本次检索中没有定位到直接闭合上述 Lipschitz 混合边界链条的接口。此记录不构成 Mathlib 中绝无替代路线的结论。

### C、D 和尚未排除的 E

- **C**。Saint-Venant 充分性需要星形开域和环境 C² 对称场，推广需建立局部势在重叠区域的刚体差及全局拼接。Eshelby 内部均匀性是三维椭球与常 Lamé 结果。任意区域的 Fourier 工具不推出任意形状内部均匀。Biot 用特定平面应变、模态与衰减，Rivlin 用指定简单剪切，抓取结果需区分接触几何与抽象正张成。J 积分演示是凸开域内光滑闭曲线的零通量，不含裂尖能量释放的证明。
- **D**。抽象 Betti、Clapeyron、商空间、变分对称及通用数学工具需要在具体运动、材料、空间、边界和载荷上实例化。字段提取按接口层单列。它们的 D 标记不否认引理本身有效。
- **E 风险**。[直接重复扫描](scripts/AuditPremises.lean)对 2,774 条主库声明展开顶层全称量词，比较可约定义下的命题前提与目标，并检查同一表达式自等，命中 0。结构打包、等价改述、隐藏在定义中的结论及不合理物理解释仍需语义核读。自动初筛按模块、类型文本与指定覆盖规则归类，尤其可能把特例模块中的通用辅助定理分入 C，或漏掉由定义引入的限制。

## 验收与复现

| 项目 | 结果 |
|---|---|
| 基线与最终 lake build | 通过，7,256 → 7,260 jobs |
| lake build LeanSolid | 通过 |
| tests/imports | 原 15 个和新增 1 个分别通过。最终改动影响的根入口与静力学入口另行复检 |
| 主库 #print axioms | 2,446 / 2,446，校验实际输出名称集合 |
| 主库 collectAxioms | 2,774 / 2,774，含私有 |
| 独立文件 #print axioms | 3 个 Noether 文件 12 项、J 积分 6 项，逐文件附加打印命令通过 |
| 公理白名单 | 仅允许 propext、Classical.choice、Quot.sound，未见 sorryAx 或额外公理 |

在仓库根目录运行以下命令。公开检查生成的 Lean 文件和原始日志位于 .lake，未纳入版本控制。独立文件不由根库构建，需分别在各自源码末尾追加对应名称的打印命令检查。

```powershell
lake build
lake build LeanSolid
Get-ChildItem tests/imports -Filter *.lean | ForEach-Object { lake lean $_.FullName }
python -X utf8 scripts/check_public.py
lake env lean scripts/AuditPremises.lean
python -X utf8 scripts/audit_ledger.py
python -X utf8 scripts/update_metrics.py --check
```
