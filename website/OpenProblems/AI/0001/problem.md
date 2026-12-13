# AI4Solid-0001 · Eshelby’s Ellipsoidal Inclusion Problem

Version 1.0.0 · Three-dimensional static linear elasticity

## Question

What displacement, total strain and stress arise throughout an unbounded solid when an ellipsoidal region acquires a prescribed uniform stress-free strain? Is the resulting total strain uniform inside the ellipsoid for every choice of the data? If so, what is the linear map from the prescribed strain to that interior strain?

## Given data and conventions

Use one fixed right-handed orthonormal Cartesian frame in the undeformed body. All derivatives are with respect to its coordinates $x$. Indices range from 1 to 3 and repeated indices are summed in tensor contractions. Write $A:B=A_{ij}B_{ij}$ for matrices and $(T:A)_{ij}=T_{ijkl}A_{kl}$ for a fourth-order tensor.

* The body is $\mathbb R^3$. For arbitrary finite $a_i>0$, let
  $D=\{x:\sum_{i=1}^3 x_i^2/a_i^2<1\}$, $\Gamma=\partial D$, and $M=\mathbb R^3\setminus\overline D$. Equal semiaxes are allowed. The unit normal $n$ points from $D$ into $M$.
* A single homogeneous isotropic elastic material occupies both regions. Its finite Lamé constants satisfy $\mu>0$ and $3\lambda+2\mu>0$. For every real symmetric matrix $A$,
  $\mathbb C:A=2\mu A+\lambda\operatorname{tr}(A)I$, with $I$ the identity.
* The eigenstrain is $\varepsilon^*(x)=\mathbf1_D(x)E^*$ for any constant real symmetric $3\times3$ matrix $E^*$. Off-diagonal entries are tensorial shear strains. No alignment of its eigenvectors with the ellipsoid is assumed. The eigenstrain is the strain a free material element would adopt at zero stress.
* Infinitesimal kinematics, perfect bonding, no body force, no interfacial force and no remote loading are assumed. There is no modulus contrast.

## Unknowns and balance

The displacement $u:\mathbb R^3\to\mathbb R^3$ determines the total strain, elastic strain and Cauchy stress by
$$
\varepsilon_{ij}(u)=\tfrac12(\partial_j u_i+\partial_i u_j),\qquad
e=\varepsilon(u)-\varepsilon^*,\qquad
\sigma=\mathbb C:e .
$$
In each open region $\partial_j\sigma_{ij}=0$. Across $\Gamma$ the traces obey
$$
u|_M-u|_D=0,\qquad (\sigma|_M-\sigma|_D)n=0 .
$$
Both tractions use the same normal. The far-field conditions are
$u(x)\to0$ and $\sigma(x)\to0$ as $|x|\to\infty$ in the exterior. No value of the discontinuous data on $\Gamma$ enters the problem.

## Solution class

Use the normalized finite-energy space
$$
V=\{v\in L^6(\mathbb R^3;\mathbb R^3):\nabla v\in L^2(\mathbb R^3;\mathbb R^{3\times3})\}
$$
with distributional derivatives. The global displacement has a single Sobolev trace on $\Gamma$. Tractions are normal traces in $H^{-1/2}(\Gamma;\mathbb R^3)$, defined locally from each side with the stated common normal. Balance including traction continuity means
$$
\int_{\mathbb R^3} [\mathbb C:(\varepsilon(u)-\mathbf1_D E^*)]:\varepsilon(v)\,dx=0
\quad\text{for every }v\in V.
$$
Here $u\in V$ excludes arbitrary rigid motions. Pointwise far-field limits refer to the smooth exterior representative. Fields in the two phases are understood almost everywhere, with one-sided traces at the interface.

## Mathematical target

For every admissible choice of data, determine the unique normalized solution and its fields in both $D$ and $M$ in a form evaluable from the data alone. Convergent integral representations with specified domains and any necessary limiting prescriptions are admissible. The characterization must account for existence, uniqueness, balance, transmission and decay in the stated class.

Decide whether for each fixed geometry and material there exists a single tensor $S$, independent of $x$ and $E^*$, such that
$$
\varepsilon_{ij}(u)(x)=S_{ijkl}E^*_{kl}
\quad\text{for a.e. }x\in D\text{ and every }E^* .
$$
If it exists, determine its action on all symmetric inputs with the convention $S_{ijkl}=S_{jikl}=S_{ijlk}$. No major symmetry is stipulated. If it fails, identify admissible data demonstrating the failure. The interior quantity here is total strain, before subtraction of the eigenstrain.
