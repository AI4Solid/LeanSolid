# AI4Solid-0002 · Ericksen’s Problem: Universal Deformations in Incompressible Elasticity

Version 1.0.0 · Local three-dimensional classification

## Question

Does every local universal deformation of a homogeneous, isotropic, incompressible hyperelastic solid agree near each material point with one of Families 0–5 defined below, including regular continuations?

## Kinematics

Let $U\subset\mathbb R^3$ be open and $X_0\in U$. A deformation $x=\chi(X)$ is $C^3$ with $F_{iA}=\partial\chi_i/\partial X_A$ and $\det F=1$ everywhere. Uppercase and lowercase indices refer to orthonormal reference and spatial Cartesian frames respectively. Restrict to an open ball $V$ centered at $X_0$ on which $\chi$ is a diffeomorphism onto $v=\chi(V)$. Neighborhoods may always be shrunk. No global injectivity is assumed.

In spatial coordinates define
$$
B(x)=F(X)F(X)^T,\quad X=\chi^{-1}(x),\qquad
I_1=\operatorname{tr}B,\quad
I_2=\tfrac12[(\operatorname{tr}B)^2-\operatorname{tr}(B^2)] .
$$
The principal stretches are the positive square roots of the eigenvalues of $B$. Their product is one. Their spatial directions are eigenvectors of $B$.

## Universality

The same $\chi$ must work for every homogeneous isotropic stored energy per reference volume $W(I_1,I_2)$. Precisely, on some such $V$ fixed independently of $W$, take all real $C^3$ functions on open neighborhoods of the attained invariant pairs. There is no explicit dependence on position and no extra convexity restriction. Write $W_k=\partial W/\partial I_k$ evaluated at the local pair.

For each $W$ there must exist a scalar $p_W\in C^2(v)$ such that, in the absence of body forces,
$$
\sigma_W=-p_W I+2W_1 B-2W_2 B^{-1},\qquad
\sum_{j=1}^3\partial_{x_j}(\sigma_W)_{ij}=0
\quad (i=1,2,3)\quad\text{throughout }v .
$$
Here $I$ is the spatial identity. The pressure includes any isotropic constitutive term and is free up to an additive constant. On any smooth local cut with spatial unit normal $n$, the required traction is $\sigma_W n$. Both pressure and traction may change with $W$. No common traction, prescribed boundary shape or global pressure around a hole is required.

## Comparison class

Independent translations and proper rotations of the reference and spatial Cartesian frames are allowed. Below $(X,Y,Z)$ and $(x,y,z)$ denote Cartesian components. Cylindrical coordinates mean $(R\cos\Theta,R\sin\Theta,Z)$ and $(r\cos\theta,r\sin\theta,z)$ in those frames. Use local real branches of the angles and positive radii. All parameters are real constants on the comparison neighborhood. For Families 1–3 let $A$ be any invertible real $2\times2$ matrix, $d=\det A$, $b\in\mathbb R^2$, $c\in\mathbb R$. Retain only patches with positive squared radii. The determinant factors below impose unit Cartesian Jacobian.

### 0. Homogeneous deformation

$\chi(X)=HX+h$ in vector notation, with $H$ constant, $\det H=1$ and $h\in\mathbb R^3$.

### 1. Cartesian to cylindrical

$$
r^2=2X/d+c,\qquad
\begin{pmatrix}\theta\\z\end{pmatrix}=A\begin{pmatrix}Y\\Z\end{pmatrix}+b .
$$

### 2. Cylindrical to Cartesian

$$
x=R^2/(2d)+c,\qquad
\begin{pmatrix}y\\z\end{pmatrix}=A\begin{pmatrix}\Theta\\Z\end{pmatrix}+b .
$$

### 3. Cylindrical to cylindrical

$$
r^2=R^2/d+c,\qquad
\begin{pmatrix}\theta\\z\end{pmatrix}=A\begin{pmatrix}\Theta\\Z\end{pmatrix}+b .
$$

### 4. Spherical radial deformation, including eversion

For the reference vector $X$ measured from the chosen center put $R=|X|>0$. With $s\in\{-1,1\}$, $Q$ orthogonal, $\det Q=s$, and $k$ constant,
$$
r^3=sR^3+k>0,\qquad \chi(X)=rQ(X/R).
$$

### 5. Logarithmic cylindrical deformation

For $a>0$, $\beta\ne0$, $R_0>0$ and constants $\alpha,\theta_0,z_0$,
$$
r=aR,\qquad
\theta=\alpha\log(R/R_0)+\beta\Theta+\theta_0,\qquad
z=Z/(a^2\beta)+z_0 .
$$

A regular continuation means that the same local formula with fixed parameters and frames, expressed in Cartesian components, extends across a coordinate singularity as a single-valued $C^3$ local diffeomorphism with determinant one. The formula must agree on the regular part of the neighborhood using compatible angle charts. This permits removable singularities only. Different formulas cannot be pasted together point by point.

## Exact scope of the classification

For every pair $(\chi,X_0)$ satisfying the local universality condition above, is there an open neighborhood centered at $X_0$ on which one fixed member of the comparison class equals $\chi$? The family and constants may depend on the neighborhood. Uniqueness of the representation is immaterial.

The quantifier includes variable invariants, repeated stretches, and three pairwise distinct spatially constant stretches with possibly varying principal directions. No symmetry, integrability of principal planes, analyticity or constancy of directions is assumed. Agreement only on a dense open subset without local continuation at the remaining points does not establish the assertion.

A negative instance must satisfy the universal equilibrium condition for every indicated $W$ and have a point at which no neighborhood admits any of the six representations, even after the allowed frame changes and continuations. Failure of a global extension alone does not qualify.
