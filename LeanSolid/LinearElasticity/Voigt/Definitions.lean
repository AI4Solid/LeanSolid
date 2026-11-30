module

public import LeanSolid.Math.Definitions

@[expose] public section

namespace LeanSolid.LinearElasticity.Voigt

open LeanSolid.Math

/-- Six components of a symmetric stress tensor in an orthonormal Cartesian basis.
The Voigt order is 11, 22, 33, 23, 13, 12, with unscaled shear components.
The caller specifies the stress measure and its configuration. -/
noncomputable def stressVector (A : Tensor 3) : Vector 6 :=
  ![A 0 0, A 1 1, A 2 2, A 1 2, A 0 2, A 0 1]

/-- Six components of a symmetric strain tensor in the same Voigt order.
Engineering shear strains are twice the tensor shear components. The stress and
strain vectors in a common basis preserve the Frobenius stress–strain pairing. -/
noncomputable def strainVector (A : Tensor 3) : Vector 6 :=
  ![A 0 0, A 1 1, A 2 2, 2 * A 1 2, 2 * A 0 2, 2 * A 0 1]

end LeanSolid.LinearElasticity.Voigt
