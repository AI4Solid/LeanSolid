# LeanSolid 与 lean-mechanics 连续介质力学对照

对照使用与此前线弹性移植一致的 [raphos-com/lean-mechanics 7e41dfe](https://github.com/raphos-com/lean-mechanics/tree/7e41dfe34f43b0095be77a8ab85a2ae9def7adf2/ContinuumMechanics)。下表的覆盖判断针对这一快照。源文件注释注明 Apache-2.0 来源。上游的 Lean 版本为 4.34.1，本库在 4.36.0 上检查适配后的代码。

## LeanSolid 已有的结果

| 方向 | 在上游快照的对应范围和 LeanSolid 的补充 |
| --- | --- |
| 运动率和客观性 | 两边有观察者变换、应变和极分解。LeanSolid 进一步连接运动场的时空导数、$\dot F=LF$、应变与面积率，以及沿材料路径的 Jaumann 率和局部应力功率。[Rates](../LeanSolid/ContinuumMechanics/Rates.lean) · [GeometryRates](../LeanSolid/ContinuumMechanics/GeometryRates.lean) · [Objectivity](../LeanSolid/ContinuumMechanics/Objectivity.lean) |
| 区域与平衡 | 两边有 Cauchy、Piola 和局部平衡。在对照的上游文件中未找到 LeanSolid 这套变形盒域与匹配分片的 Reynolds 输运，以及用实际薄柱体和四面体面参数化连接合力平衡与牵引定理的证明。区域推广仍受两库各自的参数化和积分假设约束。[PatchTransport](../LeanSolid/ContinuumMechanics/PatchTransport.lean) · [EnergyBalance](../LeanSolid/ContinuumMechanics/EnergyBalance.lean) · [Tetrahedron](../LeanSolid/ContinuumMechanics/Tetrahedron.lean) |
| 有限应变本构及失稳 | 两边有 Saint Venant–Kirchhoff、neo-Hookean、Mooney–Rivlin 和线性化。LeanSolid 另有等容／体积分裂的显式导数、不可压缩约束应力、部分 Ogden 主伸长公式，以及 Biot 深度剖面、实轴 Fourier 分解和重构。[Hyperelasticity](../LeanSolid/ContinuumMechanics/Hyperelasticity) |
| 弱式和具体边值问题 | 两边有 Korn、Galerkin、全固定 Sobolev 弱式、Airy 和径向圆筒。LeanSolid 进一步构造底部固定矩形的顶部迹和部分牵引弱解，并有本征应变能量分解和球形夹杂界面匹配。[Sobolev](../LeanSolid/Elastostatics/Sobolev) · [Eigenstrain](../LeanSolid/Elastostatics/Eigenstrain.lean) · [SphericalInclusion](../LeanSolid/Elastostatics/SphericalInclusion.lean) |

## 现有实现及来源

以下四项保留历史改编说明。实现采用本库的材料律、张量运算和场导数。

| 上游对照 | LeanSolid 的范围与证明 |
| --- | --- |
| [Stress/Criteria](https://github.com/raphos-com/lean-mechanics/blob/7e41dfe34f43b0095be77a8ab85a2ae9def7adf2/ContinuumMechanics/Stress/Criteria.lean) | [应力准则](../LeanSolid/ContinuumMechanics/StressCriteria.lean) 从偏应力双收缩定义 J₂，利用本库的迹恒等式证明对称应力下的坐标不变性，在有序主应力下比较 von Mises 与 Tresca 等效应力。 |
| [Constitutive/Ellipticity](https://github.com/raphos-com/lean-mechanics/blob/7e41dfe34f43b0095be77a8ab85a2ae9def7adf2/ContinuumMechanics/Constitutive/Ellipticity.lean) | [各向同性强椭圆性](../LeanSolid/ContinuumMechanics/Ellipticity.lean) 将声学二次型按纵波、横波刚度估计下界。单位法向时与本库 [Cartesian 波动模型](../LeanSolid/LinearElasticity/Waves.lean) 逐分量一致。维数至少为二时，两种刚度均正等价于强椭圆性。 |
| [Thermal/Thermoelastic](https://github.com/raphos-com/lean-mechanics/blob/7e41dfe34f43b0095be77a8ab85a2ae9def7adf2/ContinuumMechanics/Thermal/Thermoelastic.lean) | [热弹性](../LeanSolid/Constitutive/Thermoelastic.lean) 使用本库 Lamé 应力的可加性与齐次性，给出均匀温变下的应力偏移、自由膨胀与完全约束结果。 |
| [Fluids/Hydrostatics](https://github.com/raphos-com/lean-mechanics/blob/7e41dfe34f43b0095be77a8ab85a2ae9def7adf2/ContinuumMechanics/Fluids/Hydrostatics.lean) | [静水压](../LeanSolid/ContinuumMechanics/Hydrostatics.lean) 用本库 Newtonian 动量平衡验证静止流体，按竖直坐标差推导盒体上下表面的压力合力。 |
