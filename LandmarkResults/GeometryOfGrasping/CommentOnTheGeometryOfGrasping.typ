#let stamp="2026-12-21 03:33:59 UTC"
#set document(title: "comment on the geometry of grasping",author:"Siyuan Song")
#let sea = rgb("#00675e")
#let ink = rgb("#162e40")
#let rust = rgb("#b84923")
#set page(paper:"a4",margin:(x:22mm,top:23mm,bottom:23mm),
 header: context {set text(size:8.5pt,fill:sea); [*LeanSolid-Series/Rigid Body Mechanics* #h(1fr) GRASPING   /   01   ·   REVISION 2];line(length:100%,stroke:0.5pt+sea)},
 footer: context {line(length:100%,stroke:0.4pt+sea);set text(size:8pt,fill:ink);[EDITION   #stamp #h(1fr) #counter(page).display("01 / 01",both:true)]})
#set text(size:11pt,fill:ink)
#set par(leading:.65em,justify:true)
#show heading.where(level:1): it => block(above:4pt,below:12pt,text(size:20pt,fill:ink,it.body))
#show heading.where(level:2): it => block(above:13pt,below:5pt,text(size:13pt,fill:sea,it.body))
#let tag(t)=text(fill:rust,size:9pt,weight:"bold",tracking:1pt,t)
#let note(body)=block(fill:rgb("#eaf4f1"),inset:10pt,width:100%,radius:3pt,body)
#let next(t,h)={pagebreak();tag(t);heading(level:1,h)}
#let cite(n)=text(fill:sea,weight:"bold")[#link(<refs>)[#box[\[#n\]]]]
#let mail=link("mailto:songsiyuanxjtu@gmail.com")[songsiyuanxjtu\@gmail.com]
#let web(url,name)=text(fill:sea,link(url)[#underline(name)])
#tag[MECHANICS NOTES   /   THEOREMS 1 AND 3]
#v(6mm)
#text(size:27pt,weight:"bold")[comment on the geometry \
of grasping]
#v(5mm)
#text(size:15pt)[*Siyuan Song*#super[∗]]
#v(2mm)
#text(size:11pt,fill:sea)[With substantive contributions from OpenAI ChatGPT (Codex) to proof development and Lean formalization.]
#v(2mm)
#text(size:10pt)[#super[∗] Corresponding author, #mail]
#v(3mm)
#text(size:9.5pt,fill:sea)[#stamp  ·  Revision 2  ·  Base proofs #link("https://github.com/AI4Solid/LeanSolid/tree/1485a38")[1485a38]]
#v(3mm)

== Abstract
How many frictionless fingers can balance every force and moment on a rigid body? Markenscoff, Ni and Papadimitriou #cite(1) give a four-finger theorem in the plane and a conditional seven-finger theorem in space. We give an alternative planar proof by integrating a separating functional along the boundary. In space, four isolated contacts of an inscribed ball can pass the open-hemisphere test while their forces remain coplanar. A rectangular box realizes this configuration. The conclusion of Theorem 3 nevertheless holds under the stated charts. We give an explicit seven-finger grasp of the box. Moving the ball center controls moments without requiring differentiability of the contact selection. A finite selection argument then treats the triangle and diameter cases.

= 1. Introduction
We thank Xanthippi Markenscoff, Luqun Ni and Christos H. Papadimitriou for their outstanding paper, #emph[The Geometry of Grasping] #cite(1). Its great strength is the way a concrete question about a robot hand becomes a geometric problem about forces and moments. That insight motivated us to formalize the results in Lean and reconstruct the arguments for readers of mechanics.

A finger can push but cannot pull. Which contact positions can be chosen *before* the external load is known so that adjusting push strengths alone will balance any load? The authors use an inscribed ball to find forces that balance through its center. The challenge is to create moments without losing this balance.

#note[*Scope.* We revisit the frictionless arguments for Theorems 1 and 3. Our purpose is to supplement the original arguments. The gap we discuss concerns the cases enumerated in the proof sketch on p. 70. We also give a counterexample to a nondegeneracy assertion in the proof of Lemma 7 and recover the moment perturbation needed for the seven-finger result.]

#set text(size:11.8pt)
#set par(leading:.70em)
#next[1   /   INTRODUCTION][How the original argument fits together]
The following five steps organize the paper by logical dependence. Page numbers in this list refer to the 1990 article #cite(1). The planar and spatial branches share the counting argument. In the spatial branch, existence of closure is used again when we minimize the number of fingers.

== 1 · Count the available load components
A force and its moment together form a *wrench*. The plane has three independent components, space six. Lemma 1 (p. 63) gives the lower bounds four and seven because the coefficients of contact forces must be nonnegative.

== 2 · Attain four in the plane
Lemmas 2–3 (p. 64) connect force balance to the contacts of a maximal inscribed circle. Theorem 1 (pp. 64–67) uses the contact geometry to obtain four fingers for a nondisk. *Our change* is to exclude a separating load on the entire boundary and then select four contacts by linear dependence. This bypasses the classification of maximal circles.

== 3 · Establish that spatial closure is possible
Theorem 2 (pp. 68–69) identifies continuous rotational symmetry as the obstruction. Lemma 5 and Corollary 1 give an upper bound of twelve. This leaves a gap between the necessary seven and the sufficient twelve. We prove the direction of Theorem 2 needed to start our selection argument.

== 4 · Reduce twelve to seven under a ball condition
Lemma 6 gives a balance condition at a maximal sphere. Lemmas 7–8 discuss moments near isolated and curve contacts. Theorem 3 (p. 70) assumes four isolated contacts satisfying a strict halfspace test. The sketch considers a tetrahedron and then five- and six-contact configurations. *Our change* is to classify the smallest balancing subset of the four given radii. Its size can be two, three or four. This route needs neither additional contacts on the ball nor a curve-contact assumption. Section 4.12 derives the convex case of Corollary 2.

== 5 · Change the contact law
Lemma 9 and Theorems 4–5 (pp. 71–73) treat positive friction. Tangential forces become available and the sufficient counts drop to three in the plane and four in space. This is a separate branch.

#note[*Reading route.* Section 2 gives the common model. Section 3 replaces step 2. Section 4 uses step 3 to complete step 4. In particular, the spatial proof does not depend on the planar theorem.]

#next[2   /   MODEL][2. The contact and load model]
Let $K$ be a compact rigid body in the plane $RR^2$ or in space $RR^3$, with nonempty interior. A contact is a point $p$ on its boundary $partial K$ and a nonzero allowed inward force direction $n$. At a smooth point this is the inward normal. Section 4 specifies the spatial edge rules. Vectors are measured from a fixed origin. We use the Euclidean dot product $u dot v$ of vectors $u,v$, norm $norm(u)$ and spatial cross product $times$. Let $J(x,y)=(-y,x)$ denote a quarter turn in the plane.

== A push produces a wrench
The wrench $w$ consists of force followed by moment about the origin. In the plane the moment is a scalar, in space a vector. The two formulas are
$ w(p,n)=(n,(J p) dot n) in RR^3, quad w(p,n)=(n,p times n) in RR^6. $
Changing the origin subtracts a fixed linear function of force from moment. This transformation is invertible, so closure is independent of origin. A finger supplies any multiple $lambda w$ with $lambda>=0$. We may therefore rescale each direction positively.

For a list $w_1,...,w_N$ of $N$ legal wrenches in a load space $W$, *form closure* means that every external wrench $b in W$ admits strengths $lambda_i>=0$ such that
$ b+sum_(i=1)^N lambda_i w_i=0. $
Equivalently the cone of finite nonnegative sums equals $W$. This is positive spanning #cite(1)#cite(2). The span permits arbitrary real coefficients. Its dimension is the rank. A cone is *pointed* if it contains no nonzero vector together with its negative.

== Two tools used in both proofs
For a finite list closure is equivalent to full linear rank and a relation $sum_i a_i w_i=0$ with positive weights $a_i$. Indeed, add a large multiple of the relation to any signed representation. Conversely represent each $-w_i$ by nonnegative coefficients and add the resulting relations. Closure persists under small changes. Keep the coefficients outside a basis fixed and solve for the basis coefficients by matrix inversion.

For any family, failure of closure gives a nonzero linear functional nonnegative on every member. To see why a nonclosed cone causes no problem, a dense cone contains approximations to the vertices of a simplex surrounding zero. Those still surround zero by the preceding stability argument. Otherwise separate the closed cone from a point outside it by the separation theorem #cite(3). Scaling within the cone forces the separating functional to have one sign there. A closing family contains a finite closing list by representing both signs of a basis.

In dimension $d=dim W$, a spanning list of $d$ vectors is independent, so cannot have a positive relation. This proves the necessary count $d+1$. A particular positive relation alone only balances zero. The rank condition matters.
#next[3.01   /   DERIVATION   ·   THE PLANAR ARGUMENT][3. Four fingers in the plane]
#note[*Theorem 1.* Let a compact planar body with interior have its entire boundary traced by a continuous closed curve, regular and $C^1$ on finitely many open pieces, with the body locally to the left. Unless the body is a disk, four regular fingers suffice.]

We replace the paper’s maximal-disk case analysis by a potential on the whole boundary, followed by a finite selection argument.

== Method and notation
A separator in the plane acts on the force through a vector $a in RR^2$ and on the scalar moment through a coefficient $omega in RR$. Let $t in [0,1]$ parametrize the boundary and let $p'(t)$ denote the tangent on each regular piece. Regular means that this derivative is nonzero. The notation $C^k$ means continuous derivatives through order $k$.

The proof has two steps. First show that the whole family of regular contacts closes. If it did not, a separating functional would assign a nonnegative value to every push. On a closed boundary that value is the derivative of a single function. Second, use the freedom to move each regular contact a little to reduce a finite closing list to four members.

== The potential
Take $n=J p'(t)$, omitting normalization. A nonzero separator $(a,omega)$ would give
$ 0 <= a dot J p' + omega p dot p' = d/(d t) (a dot J p + omega/2 norm(p)^2). $
The potential is nondecreasing on every regular interval. The scalar function in parentheses is the potential. Continuity joins the intervals, and equality at the two ends makes it constant throughout.

If $omega=0$, the boundary lies in a line. This is impossible since any nonconstant linear function takes its extrema on the boundary and has positive range on an interior ball. Otherwise completing the square puts the boundary on a circle centered at $J a/omega$. The radius is positive by the same extrema argument.

The connected exterior of that circle avoids the boundary and contains points outside the compact body, so is disjoint from it. The open disk also avoids the boundary and meets the interior, hence lies in the body. Closedness gives the entire disk. Conversely its normals all pass through the center and give zero moment there. Thus every nondisk has a finite closing list.

#next[3.02   /   DERIVATION   ·   THE PLANAR ARGUMENT][Selecting four actual fingers]
== Stable lists and positive circuits
In any prescribed product of relatively open neighborhoods of legal loads, choose a list maximizing the number of independent sublists. Every independence persists nearby, so throughout a smaller product neighborhood the independent sublists are exactly the same. Call such a list *stable*. Start inside the open set of closing lists when closure is required.

Following the language of positive dependence #cite(2), a *positive circuit* is a minimal nonempty positive dependence. Its relation is unique up to scale. Otherwise subtract a multiple of a second relation up to the first vanishing coefficient, leaving a smaller dependence. Thus a rank-$r$ circuit has $r+1$ members, every proper sublist is independent, and it positively spans its linear span. Such circuits persist in a stable list by solving for coefficients in a basis of the circuit. Moreover, each member can only move locally inside that span. The other members already span it, and an escape would increase rank.

== The crossing argument
Choose a stable closing list and a positive circuit in it. No circuit can have rank one. At a regular contact the force line changes arbitrarily nearby. Otherwise nearby positions would lie on that fixed line and their derivative would be parallel to the normal, contradicting regularity. Continuity carries these changes to nearby wrenches. Rank three proves the claim, so suppose the circuit is a triangle in a plane $P$ through zero.

Choose two list members $u,v$ strictly on opposite sides of $P$. There are $a,b>0$ with $r=a u+b v in P$. Express $-r$ as a nonnegative combination of triangle members. Subtract their positive relation until some coefficient vanishes. At most two independent members remain.

#note[This is a circuit lift. The ratio $a:b$ is forced in the quotient by $P$, and the compensating coefficients are then unique on the independent support. Hence the combined relation is a positive circuit.]

If no compensator remains the new circuit has rank one. If exactly one remains, its span is a second plane meeting $P$ in the line of that member. Stability confines the shared finger locally to this line, again impossible. Two compensators therefore remain, giving a rank-three circuit and four fingers. Proportional duplicates cannot occur in it. At a regular point the inward normal is unique, so the positions are distinct. #h(1fr) $square$

== What changes in space
In a hypothetical failure of seven fingers, the same lift will give two five-dimensional spaces. Their intersection has room for four independent contacts, so mere motion no longer breaks the obstruction. We will use the moments of nearby contacts to show exactly how much motion is available.

#next[4.01   /   DERIVATION   ·   THE SPATIAL ARGUMENT][4. Seven fingers in space]
#note[*Theorem 3, chart formulation.* Let $K subset RR^3$ be compact with the boundary model below and no continuous axis of rotation. A ball of positive radius contained in $K$ touches its boundary at four distinct isolated points $b_i$. Write $c$ for its center, let $i=1,...,4$ index the contacts and let $d$ range over directions. Isolated means locally the only common point of sphere and boundary. Assume
$ not exists d in RR^3 quad forall i quad d dot (b_i-c)<0. $
Then seven admissible fingers give closure. The proof uses neither maximality of the ball nor global connectedness of the boundary.]

== Local assumptions
An axis of continuous rotation means a line about which every rotation preserves $K$. Each incident face is described locally by $F>=0$, where $F$ vanishes at the contact and has nonzero inward gradient there. Use continuous defining functions differentiable at the point and write $n$ for a unit inward gradient direction. The local models are one face, intersection of two faces, ∪ of two faces, or a finite intersection at a corner. Require a common strict inward direction for intersection constraints. For the union the two normals are independent.

On a single face take its normal. At convex intersections take the individual incident normals. At a concave dihedral (the union) take every convex mixture of the two normals, endpoints included. Positive rescaling is always free. The following regularity spells out the chart interpretation used here.

- A regular surface chart is a $C^2$ parametrization of rank two with a differentiable legal normal field orthogonal to its tangent plane.
- At a regular concave edge the position and both incident normals vary differentiably along a two-sided regular curve. The tangent is perpendicular to both independent normals. All mixtures are legal along it.
- At a convex junction two distinct inward supporting face normals are present. Each legal face contact there is a continuous limit of regular surface contacts, in both position and normal.

Every allowed contact has one of these descriptions. This leaves arbitrary reentrant vertices and singular seams outside the claim. We require no invertibility of a curvature matrix.

== Why the full family closes
Put the origin at $c$ and call the set of all scaled legal wrenches $S$. In this section $a$ denotes a translation velocity and $omega$ an angular velocity, both spatial vectors. A separator would be a nonzero rigid velocity field $V(p)=a+omega times p$ with
$ (a,omega) dot (n,p times n)=n dot V(p)>=0 $
at every legal contact. At every boundary point $p$, the velocity can be approximated by directions entering $K$ along short straight segments. Indeed add an arbitrarily small common strict inward direction and apply the first-order expansions. For a union one inward branch suffices. Interior points impose no constraint.

#next[4.01   /   EXAMPLE AND TEXTUAL NOTE][Why the open hemisphere matters]
In #cite(1), pp. 69–70, the halfspaces are defined by strict inequalities. A single direction satisfying all four inequalities would place the four radii in a common open hemisphere. Its absence puts zero in their convex hull, possibly on its boundary. Here is a test case. Write $e_1,e_2,e_3$ for the coordinate unit vectors and $z$ for height.

#align(center,box(width:123mm,height:49mm)[
#place(top+left,dx:6mm,dy:3mm,rect(width:42mm,height:42mm,stroke:.9pt+ink))
#place(top+left,dx:6mm,dy:3mm,circle(radius:21mm,stroke:1pt+sea))
#for (x,y) in ((6,24),(48,24),(27,3),(27,45)){
place(top+left,dx:(x - 1.1)*1mm,dy:(y - 1.1)*1mm,circle(radius:1.1mm,fill:rust))}
#place(top+left,dx:25mm,dy:21mm,[$O$])
#place(top+left,dx:64mm,dy:3mm,rect(width:21mm,height:42mm,stroke:.9pt+ink))
#place(top+left,dx:64mm,dy:13.5mm,circle(radius:10.5mm,stroke:1pt+sea))
#place(top+left,dx:60mm,dy:24mm,line(length:30mm,stroke:(paint:rust,dash:"dashed")))
#place(top+left,dx:92mm,dy:20mm,[$z=0$])
#place(top+left,dx:92mm,dy:2mm,[$z=2$])
#place(top+left,dx:92mm,dy:41mm,[$z=-2$])
])
#text(size:9.5pt,fill:sea)[*Figure 1.* Horizontal and vertical central sections, drawn at different scales. All four contacts (orange, left) lie in the dashed plane (right).]

== The missing configuration
In the box $K=[-1,1]^2 times [-2,2]$ the unit ball about $O=0$ is largest by the width in the first coordinate. Equality in $|p_i| <= norm(p)=1$ for $i=1,2$ gives precisely the isolated contacts $plus.minus e_1,plus.minus e_2$. No open hemisphere contains opposite points. Yet all four inward forces have zero third component. Even the full contact set of this ball supplies neither a tetrahedron nor the five or six contacts discussed on p. 70. Continuous axial symmetry is impossible since it would fix each of the finitely many vertices.

#note[The authors explicitly call the proof a sketch and anticipate “a much more exhaustive case analysis” for the general question (#cite(1), p. 71). We supply the missing cases under the stated four-contact condition. The proof selects contacts from the whole body. It need not use the four original points as fingers.]

== A wording note on p. 70
The tetrahedral sketch in #cite(1) says “inscribed circle” where the three-dimensional context calls for an inscribed sphere. We read this as a minor typographical slip. The separate issue illustrated in Figure 1 is a gap in the case split. Our argument supplies the missing cases without changing the strict inequality.

== What a stronger hypothesis would lose
For each pair of opposite radial vectors the sum is zero. Any combination still lies in the horizontal plane. A proof requiring the four forces to span space would exclude this box. To resist a vertical force or a twist the selection must use other points on its boundary. We will return to the box after the diameter argument.

#next[4.02   /   CURVATURE][An isolated touch can be degenerate]
In the argument for Lemma 7 on p. 70 of #cite(1), the linear system for the first-order displacement becomes singular when
$ (1-kappa_1 r)(1-kappa_2 r)=0, $
where $r$ is the ball radius and $kappa_1,kappa_2$ are the principal curvatures with the sign chosen positive on the inscribed sphere. The sketch associates this degeneracy only with curve or area contact. The following example separates second-order agreement from the actual contact set.

== Local example from Review 001, A3
Let $rho^2=x^2+y^2$ and use the lower graph of the unit sphere centered at zero. For $0<=rho<1$ set
$ h(rho)=-sqrt(1-rho^2)-rho^4, quad p=(x,y,h(rho)). $
Take the body locally above the graph. The gap to the sphere is exactly $rho^4$, so the contact $b=(0,0,-1)$ is isolated. Yet
$ h(rho)=-1+rho^2/2-7rho^4/8+O(rho^6). $
The graph has zero slope and identity Hessian at the contact. Both principal curvatures equal one. For $rho>0$ an inward normal before normalization is $N=(-x h'/rho,-y h'/rho,1)$, where the prime denotes differentiation in $rho$. Direct multiplication gives
$ p times N = (1+h h'/rho)(y,-x,0), quad
 1+h h'/rho = 4 rho^2+O(rho^4). $
Since $norm(N)=1+O(rho^2)$ the moment of the unit normal has magnitude $4rho^3+O(rho^5)$. Here $O(rho^k)$ means bounded in magnitude by a constant times $rho^k$ near zero. Every differentiable contact path through $b$ therefore has zero first moment derivative. For a transverse center shift $t e_1$, a nearest point minimizes $norm(p-t e_1)^2$. At an interior minimum the derivative equations give $(1+h h'/rho)(x,y)=(t,0)$. Thus $rho$ is asymptotic to $(abs(t)/4)^(1/3)$ as $t$ tends to zero. The contact need not move differentiably for its moment to have a first-order term.

== A compact example with a largest ball
For a unit vector $b$, intersect the cap $2-2 norm(p)^2+(b dot p-1)^2>=0$ with $b dot p>=-1$. Writing $s=b dot p$, the cap inequality becomes $(s+1)^2+2 norm(p-s b)^2<=4$. This compact body contains the unit ball and lies between $s=-1$ and $s=1$, so no larger ball fits. The upper contact at $b$ is isolated. The cap gradient is $-4p+2(s-1)b$. Its moment is $2(s-1)(p times b)$, with zero derivative at $b$ even after normalization. This is the example checked in Lean.

#note[The counterexamples invalidate the nondegeneracy step. The desired leading moment is recovered below by differentiating the moment with respect to a displacement of the ball center.]

#next[4.02   /   DERIVATION   ·   LOCAL GEOMETRY][Moving the ball, measuring the moment]
== Finishing the separation argument
We give a distance proof of the tangency principle associated with Nagumo #cite(4). With $t$ now denoting time, let $x(t)$ solve $x'=V(x)$ and let $p$ be any nearest point in $K$ to $x(t)$. Write $d(x,K)$ for distance to the body. Comparing with short entering segments at $p$ gives $(x-p) dot V(p)<=0$. Thus the upper right derivative of $d(x(t),K)^2$ is at most
$ 2(x-p) dot V(x)=2(x-p) dot V(p)<=0. $
Here comparison with the fixed point $p$ gives the derivative bound, and the rotational part is skew. A continuous function with nonpositive upper right derivative is nonincreasing (for arbitrarily small $epsilon>0$ subtract $epsilon t$ and use the last minimum on an interval of alleged increase). The forward flow preserves membership. Compactness excludes a nonzero translation and, if $omega!=0$, drift along $omega$. With $a dot omega=0$, the point $(omega times a)/norm(omega)^2$ is stationary. The resulting rotation is periodic, giving invariance in both directions, contrary to hypothesis. Thus $S$ closes.

== The isolated-touch lemma
We replace the local curvature calculation of Lemma 7 #cite(1), p. 70, with the following construction. For an isolated touch $b$ of the ball centered at zero let $a=-b$. Given a center velocity $v in RR^3$, minimize $norm(q-t v)$ on the boundary in a small closed neighborhood of $b$ with no other initial minimizer. Compactness and uniqueness at zero imply every choice $q(t)$ tends to $b$. Thus minimizers are interior to the neighborhood for small $|t|$. The open ball about $t v$ up to this local distance lies locally on the body side at $q(t)$.

For detail, choose the minimizing neighborhood a closed ball about $b$. Its interior intersected with the open moving ball is convex and avoids the boundary. It contains a fixed point slightly inward along the original radius for small $|t|$, so the intersection lies in the interior of $K$.

Write $n=t v-q(t)$. Every direction $u$ with $n dot u>0$ enters this ball. At an intersection each supporting gradient must therefore be a positive multiple of $n$ by halfspace inclusion. This excludes a convex junction. At a union, $n$ lies in the cone of the two gradients. Otherwise separation gives $n dot u>0$ and both gradient products nonpositive, made strictly negative by a small common outward perturbation, a contradiction. Hence $n$ is legal up to scale.

#note[The selected loads tend to $(a,0)$ and their moments satisfy
$ M(t)=q(t) times (t v-q(t))=t b times v + o(t). $
Thus every velocity in $a^perp$ occurs for the moment, with both signs of time. Here $o(t)$ divided by $t$ tends to zero. No derivative of $q(t)$ is needed.]

#next[4.03   /   DERIVATION   ·   LOCAL GEOMETRY][What nearby loads span]
From now on $x,y,z$ denote wrenches unless otherwise stated. For $x in S$ write $L_x$ for the span of all sufficiently close loads. The spans of shrinking neighborhoods stabilize by finite dimension. Consequently nearby $y$ have $L_y subset.eq L_x$. We call this the local span. For a load $x$, write $M(x)$ for its moment about the ball center. A load at an isolated touch also has at least one differentiable two-sided motion transverse to its line. Move along a regular surface or along the edge with fixed weights. Measured about the initial point the moment derivative is $u times n !=0$ for the nonzero tangent $u$.

== Two tangent velocities on a dense family
At a regular face take the representative $(p,n)$ of a load. Write $n^perp$ for the plane perpendicular to $n$. Every $v perp n$ occurs as position velocity, with force velocity denoted by $D v$ satisfying
$ w dot D v = v dot D w quad (v,w perp n). $
Here $w$ is a second tangent vector. Write $p_i$ for the position derivative in chart coordinate $i$. Differentiate $n dot p_i=0$ in coordinate $j$ and interchange the mixed position derivatives by Clairaut’s theorem #cite(5). This gives the identity on the coordinate basis and hence on all tangent vectors. At a strict edge mixture let $u$ be the edge velocity and $d$ the derivative of the fixed combination $n$. Varying the two positive coefficients adds any vector of $u^perp$ to the force rate. Represent the same load at $p+r n$ for $r!=0$ with $u dot (u+r d)!=0$. Set
$ alpha=(u dot v)/(u dot (u+r d)), quad D v=(v-alpha u)/r. $
Then $D v-alpha d perp u$, so it is available by changing weights while traversing the edge at speed $alpha$. The shifted representative has velocity $alpha u+r D v=v$, and the displayed operator is symmetric. The actual finger stays on the edge because $(p+r n) times n=p times n$. Strict mixtures approximate endpoints, and incident faces approximate convex junctions. These regular loads are therefore dense.

== The rank-three classification
Every local span contains a regular load and its two independent tangent derivatives. Indeed, differences of sufficiently close loads stay in the span and a linear subspace in finite dimension is closed. Measure moments about its representative point. The derivatives project to $v times n$ spanning $n^perp$, while the load itself has zero moment. Thus $dim L_x>=3$. In case of equality the whole span has the form
$ (lambda n+B m,m), quad m in n^perp, quad B m in n^perp. $
Here $m$ is the local moment, $lambda$ a real scalar, and $B$ the linear map giving the force component perpendicular to $n$ at a given moment. Every actual force line satisfies $f dot m=0$. Along the two-sided motions above, dividing $m(t) dot B m(t)=0$ by $t^2$ and taking limits gives $m dot B m=0$ on the plane. Thus $B$ is skew, a scalar multiple of $m mapsto n times m$. If zero, this is the space of parallel forces. Otherwise all lines pass through one point on the normal line: for $B m=k n times m$ take the point $-n/(k norm(n)^2)$ relative to the representative.

#next[4.04   /   DERIVATION   ·   LOCAL GEOMETRY][One radial direction per small span]
Two distinct rank-three spaces just classified intersect in a line. For two centers it is the joining line's wrench, for parallel families of different directions it is a pure moment perpendicular to both, and for a center and a parallel family it is the specified direction through the center. Their sum has dimension five.

Suppose a rank-four local span $T$ contains a rank-three one $H$. With force $f$ and moment $m$, the quadratic form $Q(f,m)=f dot m$ vanishes on $H$, so on $T$ it factors as a defining linear form of $H$ times another linear form. The second factor is nonzero because the polar form $Q(h+k)-Q(h)-Q(k)$ on vectors $h,k$ pairs each force coordinate with a moment coordinate and is nondegenerate on the six-space and a totally null subspace has dimension at most three (it lies in its orthogonal complement). Nearby actual loads span $T$, so some lie outside $H$. Near such a load all legal loads lie in the second hyperplane of $T$. Its local span has rank at least three, hence equals that hyperplane, contradicting the sum dimension five. Thus distinct local spans always sum to dimension at least five.


== Rotation inside a local span
Let $T=L_x$ have dimension at most four, where $x=(a,0)$ comes from an isolated touch. The moment map $M(f,m)=m$ sends $T$ onto a space containing $a^perp$ by the isolated-touch lemma. Write $RR x$ for the line generated by $x$ and $ker$ for the null space. We claim
$ ker(M|_T)=RR x. $
If there were a second independent radial load $(b,0)$ in $T$, dimension counting would give $M(T)=a^perp$ and kernel dimension two.

For every regular load $(n,p times n)$ sufficiently near $x$, set $u=a times p$. Since $a dot M$ vanishes throughout $T$, $u perp n$. Differentiation along every tangent velocity $v$ gives
$ 0=(a times v) dot n + u dot D v = v dot (D u-a times n). $
So $D u-a times n$ is parallel to $n$. Subtract the corresponding multiple of the original load from the derivative along $u$. This puts
$ (a times n, u times n + p times (a times n)) =
(a times n, a times (p times n)) in T. $
The regular loads in this neighborhood span $T$ by density. The linear operation rotating both components infinitesimally about $a$ therefore preserves $T$. Applying it to $(b,0)$ gives a third independent kernel vector $(a times b,0)$, a contradiction.

#note[*Projected velocities.* On $T$ modulo $RR x$, moment is injective. Therefore any linear map on $T$ killing $x$ factors through moment. For the quotient itself, the attainable first derivatives contain a two-plane, even when the unprojected force has no derivative. Positive rescaling preserves all these statements.]

#next[4.05   /   DERIVATION   ·   BALANCE][Three possibilities for the four radii]
Returning to the four touches, the hemisphere condition says exactly that zero belongs to the convex hull of $a_i=c-b_i$. Otherwise the nearest point of that hull to zero strictly separates it. Choose a minimal positive balance among these vectors. Its rank is one, two or three. These give a diameter, a noncollinear triangle, or a tetrahedron.

== The tetrahedron closes directly
In rank three all four radii occur, with positive weights $lambda_i$. Any three are independent. Choose independent $m_i in a_i^perp$ for $i=1,2,3$. For instance take $m_1$ outside $a_3^perp$, then $m_2$ off its line and $m_3$ outside their span. The latter choice exists because their plane contains $m_1$.

At the first three touches use the two perturbations with moment rates $plus.minus m_i$, leaving the fourth load unchanged. For $t>0$ divide all moments by $t$, an invertible linear operation. The seven resulting columns tend to
$ (a_1,plus.minus m_1), quad (a_2,plus.minus m_2), quad (a_3,plus.minus m_3), quad (a_4,0). $
Pair differences span the moment space and pair sums span the force space. Weights $lambda_i/2$ on each pair member and $lambda_4$ on the last give a strict balance. Openness proves closure for sufficiently small positive $t$, hence also before dividing by $t$. This recovers the tetrahedral construction with the degenerate-curvature issue removed.

== Suppose henceforth that seven never suffice
Choose a stable finite closing list from $S$ as on page 5. Every positive circuit has rank at most five, since a rank-six one closes with seven. Let a circuit of maximal rank span $P$. Each local span of its members lies in $P$ by stability.

Project the list to the quotient by $P$ (identify vectors differing by a member of $P$), removing zero images. It closes there, so choose a positive circuit in the quotient. The corresponding positive sum upstairs belongs to $P$. Compensate its negative by the first circuit, subtracting the first circuit relation until only an independent sublist $A$ remains (possibly empty). The combined sublist is a circuit. Indeed, projection determines all the outside coefficients up to scale, and independence then determines the rest. Write $R$ for its span. The same quotient computation shows
$ P ∩ R = "span" A, quad R ⊈ P. $
Indeed every combination of the outside members landing in $P$ is proportional to their balanced sum.

#next[4.06   /   DERIVATION   ·   THE OBSTRUCTION][Two hyperplanes and four shared loads]
For the dimension count only, write $p=dim P$, $r=dim R$ and $k=|A|$ (the number of compensators). We have $3<=r<=p<=5$ and $k<r$. In any stable circuit of rank at most four all member local spans must coincide, since distinct ones sum to dimension at least five. They then equal the circuit span.

If $k=0$, dimension forces $p=r=3$, contradicting the sum rule for rank-three spans. If $k>0$ and $r<=4$, a shared member has local span $R$ contained in $P$, impossible. Thus
$ p=r=5, quad k=4, quad T=P ∩ R="span" A. $
Each shared member has local span in $T$, and these spans coincide by the same sum rule. Hence all equal $T$. Index the shared loads and write $A=(A_1,...,A_4)$ as a basis of $T$, and $C(A)$ for its closed nonnegative cone. Each circuit consists of $A$ and two members outside $T$.

== Crossing a hyperplane
Choose a nonzero linear functional $f$ with $P=ker f$. For legal loads $u,v$ on opposite sides, define $D_P$ as the closed convex cone generated by
$ -(u/f(u)+v/(-f(v))) quad (u,v in S, f(u)>0>f(v)). $
Define $D_R$ analogously. We show $D_P subset.eq C(A)$, and likewise for $R$.

First take a crossing pair in the stable list. Compensate its normalized sum using the $P$ circuit exactly as before. The new circuit has span meeting $P$ in the span of the independent compensators. The dimension argument just given applies again: the new rank is at most five, the old rank is five, and the quotient rank is one. Exactly four compensators remain. At least two belong to $A$ since the old circuit has only two other members. Even one such member forces the intersection to contain its local span $T$. Thus the intersection equals $T$, and all four compensators are precisely $A$.

For an arbitrary pair append it to the original list and approximate in the product by stable lists. The two old circuits persist. The four shared members stay in $T$ and independent. Each other original circuit member stays in its own hyperplane because its local span lies there, and stays outside $T$. Thus $P,R,T$ remain fixed. Crossing signs persist and the compensating coordinates in the moving basis converge by continuity of inversion. This proves the cone assertion for every pair.

#note[Fix one load outside $P$ in the $R$ circuit. Pair any load outside $P$ with the opposite side of that circuit. The sum lies in $T$, so the load lies in $R$. Hence $S subset.eq P union R$. Both crossing cones are pointed because $C(A)$ is.]

#next[4.07   /   DERIVATION   ·   SELECTION][Changing one member of the basis]
Use either hyperplane, denoted $P$, with its six-member circuit. Everything below applies with the roles interchanged. Write $D=D_P$.

The aim is to insert a prescribed load into a basis of the common four-space while still containing every normalized crossing in its cone. The loads in the basis are legal contacts. The cone vectors serve only as tests and need not themselves be legal.

== Two useful consequences
If $y in S ∩ P$ can be approached by loads outside $P$, then $-y in D$. Indeed pass to a subsequence on one side, pair with a fixed load on the other, and multiply the normalized expression by the absolute value of the vanishing $f$ coordinate. Also $dim "span" D>=2$. Otherwise, fixing opposite partners shows all outside loads lie in the sum of a single line and $"span" D$, of dimension at most two. Near an outside point this contradicts the lower bound three.

If $L_z=T$, all sufficiently near legal loads have that same local span by the sum rule. Thus each of these neighborhoods spans $T$, even after shrinking around any one of its points. In particular choices avoiding any given proper subspace are open and dense there. This permits finitely many simultaneous generic choices of the four basis members. Both original circuits persist for small changes in $A$.

== Exchange rule
In basis $A$ use subscripts for coordinates, so $d_i$ is the coefficient of $A_i$ in $d in T$. Write $z_i$ for coordinates of $z$ with $L_z=T$. Suppose some $z_i>0$. Then one can replace a member $A_j$ by $z$ so that
$ z_j>0, quad d_i z_j >= d_j z_i quad (d in D, i != j). $
These inequalities just say $D$ stays in the new basis cone. We also need the limiting form when a replacement coefficient tends to zero.

== Lemma 4.7.1 · Uniqueness in a stable list
First assume the list including $z$ is stable. Write the original positive circuit relation as
$ sum_(i=1)^4 c_i A_i + alpha w_1 + beta w_2=0, $
where $w_1,w_2$ lie outside $T$ and every coefficient is positive. Substitute $z=sum_i z_i A_i$ with entering coefficient $lambda=min_(z_i>0) c_i/z_i$. We obtain
$ lambda z + sum_i (c_i-lambda z_i) A_i + alpha w_1 + beta w_2=0. $
If two or more coefficients vanish, at most two of the $A_i$ remain. Let $H$ be their span together with $w_1,w_2$. Then $z in H$ and $dim H<=4$. Holding the other members fixed, stability prevents $z$ from leaving $H$ locally, since that would raise the rank of this sublist. Thus $T=L_z subset.eq H$, forcing $H=T$. But $w_1 in H$ lies outside $T$. This proves uniqueness. The argument uses the two outside members in $H$ and imposes no sparsity on the original coordinates of $z$.

#next[4.07   /   EXCHANGE][From stable lists to prescribed loads]
== Lemma 4.7.2 · One prescribed exchange
In a stable list let $j$ be the unique index discarded in Lemma 4.7.1. Since $z_j>0$, replacing $A_j$ by $z$ gives a basis of $T$. Together with $w_1,w_2$ it spans $P$ of dimension five. The six remaining loads have a strictly positive relation and hence form a circuit. The crossing argument of §4.06 applies to this stable circuit with four members of local span $T$. Thus $D$ lies in the new cone. For $d in D$ the new coordinates are
$ d'_j=d_j/z_j, quad d'_i=d_i-d_j z_i/z_j quad (i!=j). $
Their nonnegativity gives the exchange inequalities of §4.07.

Now append a prescribed legal $z$ with $L_z=T$ to the original list. Approximate the enlarged list in shrinking product neighborhoods by stable lists as in §3. The old circuits persist under these perturbations. The four shared members remain independent in $T$, and all outside members remain in their respective hyperplanes and outside $T$. Hence $P,R,T$ and $D$ are fixed. The entering member still has local span $T$ by the local sum rule. Normalize the old relation by fixing one outside coefficient at one. The others converge by basis inversion. On a subsequence the discarded index $j$ is constant. Its ratio $z_j/c_j$ converges to the maximum of the limiting ratios, which is positive. Thus $z_j>0$ in the limit, and the closed inequalities persist for every $d in D$.

== Lemma 4.7.3 · Two prescribed exchanges
Let $x,u$ be legal with $L_x=L_u=T$. Suppose some coordinate of $x$ is positive and for a fixed $s in D$ with all $s_i>0$ the maximum of $x_i/s_i$ is strict at $j$. Suppose in the basis with $x$ replacing $A_j$ some surviving coordinate of $u$ is positive and $u'_j<0$.

Approximate the list with *both* entries simultaneously as above. The first exchange inequalities applied to $s$ force its discarded index to maximize the perturbed ratios. Strictness forces that index to equal $j$ eventually. Because $x_j>0$, the coordinate formulas above with $z=x$ are continuous, including division by $x_j$. Thus the positive surviving coordinate and negative entering-slot coordinate of $u$ retain their signs. The new circuit and the second entering member form a sublist of the same stable list and inherit stability. Apply Lemmas 4.7.1–2 again to replace a survivor. Take a subsequence with fixed discarded survivor $k$. Passing to the limit gives
$ d'_i u'_k >= d'_k u'_i quad (d in D, i!=k). $
If $s'_i>0$ on the survivors, setting $d=s$ forces $u'_k/s'_k$ to be their positive maximum. This is the case in §4.10.

#next[4.08   /   DERIVATION   ·   THE TRIANGLE][A balance supported on three radii]
Scale the three loads to $x+y+z=0$ with no two collinear. Each is radial, from an isolated touch. We continue under the assumption that seven fail.

== Locating a confined member
Here and below a balanced list has been positively rescaled so that its sum is zero. For any balanced list, group loads outside $T$ into those outside $P$ and those outside $R$ using the cover. Each group has total in $T$: applying $f$ kills every member except the first group, which lies in $R$, and similarly for the functional defining $R$. Each group's negative sum lies in the corresponding crossing cone. Indeed the positive and negative absolute $f$ values have equal total $s$. For a nonempty group weight every normalized pair by $|f(u) f(v)|/s$ and sum.

If a member $z$ lies in $T$ but $L_z != T$, the sum rule prevents $L_z subset.eq T$. It escapes at least one hyperplane locally, hence $-z in C(A)$ by §4.07. If no member has local span $T$, the negative group sums and these individual negatives all lie in the pointed cone $C(A)$ and sum to zero. Each must vanish. No individual load vanishes. The triangle would therefore lie entirely outside one hyperplane, say $P$, and its pair contributions would each vanish. That would give collinear members, impossible.

Relabel so $L_z=T$. By radial uniqueness in §4.04 neither of the other two belongs to $T$. They lie outside the same hyperplane $P$, with opposite $f$ values. Thus $z in D_P$. Since $z!=0$ has a positive coordinate, exchange it into the basis. Now $D_P$ lies in a basis cone with $z$ as one of its generators.

== A moment that cannot move
Choose $f(x)>0$. Take the perturbation $x(t)$ from §4.02 with moment derivative $m!=0$. The curve
$ h(t)=-x(t)-f(x(t))/(-f(y)) y in D_P, quad h(0)=z $
has moment derivative $-m$ because $y$ is radial. Project $T$ modulo $RR z$. Its moment map is injective on this quotient, so the projected curve is differentiable at zero, with nonzero derivative. But the projected cone is contained in the nonnegative octant of the remaining basis members. All three coordinates vanish at zero and have a two-sided minimum there. Their derivatives are zero. This contradiction settles the triangle.

#note[Only the moment was differentiated. The coefficient of $y$ can be merely continuous because its contribution to the moment is identically zero.]

#next[4.09   /   DERIVATION   ·   THE DIAMETER][Trapping both ends of a diameter]
Scale the two opposite radial loads to $x,-x$. Both admit differentiable two-sided motions off their own lines. They belong to $T$. Indeed if $f(x)>0$, move $x$ along such a path $u(t)$ and pair it with $-x$. The curve
$ -u(t)+ f(u(t))/f(x) x in D_P $
starts at zero in a pointed closed cone, so its derivative belongs to both that cone and its negative, hence vanishes. This contradicts transversality. Reverse the sign of $f$ if needed and repeat for $R$.

Choose the sign of $x$ so that at least one coordinate in $A$ is positive. Escape from either hyperplane would imply $-x in C(A)$, impossible. Thus $L_x subset.eq T$ and the sum rule forces equality.

== A load in the crossing cone cannot move freely
If $-x$ escapes $P$, then $x in D_P$. Choose $q in D_P$ independent of $x$ by §4.07. Perturb the shared basis so that any two of its members are independent modulo $U="span"(x,q)$. To do this, avoid $U$ and then the spaces $U+RR A_i$ for previously chosen members, using local spanning in §4.07. This leaves $T,P,R$ unchanged. Equivalently every two-row minor of the two coordinate columns $x,q$ is nonzero: a vanishing minor gives a nonzero combination supported on the complementary two members.

All coordinates of $x,q$ are nonnegative. Put $s_i=x_i+q_i>0$. The ratios $x_i/s_i$ are distinct by the minors. For every nearby legal $u$ the local span is $T$ and some coordinate is positive. The exchange inequalities with $d=x+q$ require the discarded index to maximize $u_i/s_i$. It is therefore a fixed $j$ near $x$, and $x_j>0$.

Apply the inequalities with $d=x$ itself. For all $i!=j$,
$ x_i u_j-x_j u_i>=0. $
Along the transverse path through $x$ these functions start at zero. Differentiating at their two-sided minima forces $u'(0)=(u'_j(0)/x_j)x$, impossible. The same reasoning excludes escape of $-x$ from $R$. Hence $L_(-x)=L_x=T$.

#note[Both ends are now available for exchange. They are opposite vectors, so after inserting one we must perturb the other before attempting a second insertion.]

#next[4.10   /   DERIVATION   ·   THE DIAMETER][Why two exchanges force a plane]
Fix $D=D_P$. We prove that every independent pair $q,r in D$ spans a plane containing $x$. Suppose $x$ is outside $U="span"(q,r)$. Choose the basis as in §4.09 with every pair independent modulo $U$, and also every member outside $U+RR x$. Both are finite open dense requirements. Choose the sign of $x$ with a positive coordinate in this basis.

Write $s=q+r$. The two-row minors are nonzero, so $s_i>0$ and the ratios $q_i/s_i$ are distinct. Inserting $x$ must discard some $A_j$ with $x_j>0$. For each $i!=j$ the two inequalities
$ q_i x_j-q_j x_i>=0, quad r_i x_j-r_j x_i>=0 $
cannot both be equalities, by the minors. Hence $x_j/s_j$ is the unique maximum. In the new basis, retaining label $j$ for $x$, write primes for coordinates. Then
$ d'_j=d_j/x_j, quad d'_i=d_i-d_j x_i/x_j quad (i!=j). $
In particular $s'_i>0$ for all indices. On the three surviving indices the ratios $theta_i=q'_i/s'_i$ are still distinct. A vanishing minor on two survivors would give a nonzero vector of $U$ in the span of $x$ and the third survivor, contradicting the additional avoidance requirement.

== Inserting a perturbation of the opposite end
For $u$ close to $-x$, put $v_i=u'_i/s'_i$ on the three survivors. Whenever $max v_i>0$ a second exchange is possible and discards a survivor $k$, since $u'_j<0$. The closed inequalities give
$ v_k=max_i v_i, quad theta_i v_k>=theta_k v_i, quad
 (1-theta_i)v_k>=(1-theta_k)v_i. $
Apply Lemma 4.7.3 for each fixed $u$ with $d=s,q,r$ in turn. The first maximum is strict by the minors and all surviving $s'_i$ are positive. The same survivor $k$ works in all three inequalities, since it is chosen before taking the limit for any $d$.

At $-x$ all survivor coordinates vanish. Their normalized projection kills exactly $RR x$ in $T$. Section 4.04 therefore supplies a two-plane of attainable derivatives of $v$. Divide the inequalities by $t>0$ along a realizing path and pass to a subsequence fixing $k$. Every derivative with positive maximum must satisfy the same inequalities.

#next[4.11   /   DERIVATION   ·   THE DIAMETER][The contradiction and the seventh finger]
== A tied maximum
Let $v$ now denote a derivative vector in the plane from the preceding page, and $w$ another vector in that plane. Every two-plane in $RR^3$ has a vector with a strictly positive maximum attained at least twice. Take a vector with positive maximum by choosing its sign. If its maximizer $i$ is unique, choose a nonzero vector in the plane with coordinate $i$ zero and some other coordinate positive. Add increasing multiples of this vector until a second coordinate first reaches the fixed maximum. This occurs at the smallest positive crossing time
$ min_(w_l>0) (v_i-v_l)/w_l. $

For that derivative let $k$ be the index supplied in §4.10 and $i!=k$ another maximizer. Their common value is positive. The two inequalities give $theta_i>=theta_k$ and $1-theta_i>=1-theta_k$, contrary to distinctness. Thus every independent pair in $D_P$ spans a plane containing $x$.

== Returning to the fourth contact
The span of $D_P$ has dimension exactly two. It has dimension at least two by §4.07. Three independent cone vectors would have three pair planes whose intersection is zero, yet each would contain $x!=0$. Denote this two-plane by $U_P$. The identical argument gives $U_R$ containing $x$.

For any legal load $y$ outside $P$, fix an outside partner $w$ on the opposite side. All nearby loads $y'$ remain on the same side as $y$. The normalized crossing formula implies
$ y' in U_P + RR w. $
The space on the right has dimension three since $U_P subset.eq T$ and $w$ is outside $P$. The local rank bound forces equality with $L_y$. In particular $x in L_y$. The analogous statement holds outside $R$.

Of four distinct points on one sphere, at most two lie on the chosen diameter. Take any remaining radial load $y$ off that line. If $y in T=L_x$, radial uniqueness at $x$ is violated. Otherwise it is outside at least one hyperplane. Its rank-three local span then contains $x$, violating radial uniqueness at $y$. This eliminates the last obstruction. #h(1fr) $square$

#note[*What was proved.* Failure of seven legal fingers led to a contradiction in every possible minimal balance. Six or fewer vectors cannot positively span six dimensions: full rank with six leaves no dependence. The bound is therefore exactly seven. The box on page 7 belongs to the diameter case. Its unused off-axis touch is precisely what the final step needs.]


#next[4.12   /   CONSEQUENCE][Convex polyhedra]
*Corollary (convex case of Corollary 2 in #cite(1)).* Every bounded full-dimensional convex polyhedron in three dimensions admits a seven-finger grasp.

Use the irredundant description $K=⋂_(i=1)^N {p:n_i dot p<=h_i}$ with distinct facets, outward unit normals $n_i$ and offsets $h_i$. The flat faces are regular. At any edge or vertex two different supporting normals exist, and a vector toward an interior point points strictly inward at every active face. Each incident normal extends from its open face. A continuous rotation preserving this polyhedron would fix every vertex by continuity, impossible because the vertices span space affinely.

== Active faces of a largest ball
A ball of center $c$ and radius $r$ lies in $K$ precisely when $n_i dot c+r<=h_i$ for every $i$. The minimum of the finitely many clearances $h_i-n_i dot c$ attains a positive maximum on the compact set $K$. Choose a maximizing center with as many active constraints (equalities) as possible.

At each active face the point $b_i=c+r n_i$ lies on its plane and in the ball, hence in the face. Conversely a boundary touch must lie on a supporting plane, which by containment is tangent to the ball at that point. Two distinct facets cannot share a touch, since a sphere has a unique supporting plane there. All touches are therefore isolated and in relative face interiors.

Zero belongs to the convex hull of the active normals. Otherwise strict separation gives a direction with negative dot product against all of them. Moving the center a short distance in that direction increases every active clearance, while all inactive ones remain larger than $r$ by finiteness. This contradicts maximality.

== Obtaining four distinct touches
With at most three active normals, the balance makes their span at most two-dimensional. Choose a nonzero direction perpendicular to all of them. Along it the active equalities persist, and the inactive inequalities hold for a positive time. Boundedness forces a first new equality at finite distance. Throughout this motion each old tangent point stays in the ball and on its plane, hence on its face. The new center contradicts our choice of the largest active set.

Reduce the convex balance to minimal support. The circuit argument of §3 gives at most four normals. If necessary add other active normals to reach four, keeping zero in the hull. Since $b_i-c=r n_i$, the strict hemisphere test follows. Theorem 3 applies. #h(1fr) $square$

#next[4.13   /   WORKED EXAMPLE][Seven contacts you can check by hand]
Return to the box $[-1,1]^2 times [-2,2]$. Review 001, B2 supplies the following rational positions, inward unit normals and positive preload. Each point has exactly one coordinate at a bound. Its normal points from that face into the box. The two contacts on $y=1$ are distinct.

#align(center,table(columns:(11mm,52mm,44mm,23mm),align:center,inset:5pt,stroke:(x,y)=>(bottom:0.45pt+rgb("#bdd4d2")),fill:(x,y)=>if y==0 {rgb("#eaf4f1")},
[$i$],[Position $p_i$],[Normal $n_i$],[Weight $lambda_i$],
[1],[$(1,0,-3/2)$],[$(-1,0,0)$],[5],
[2],[$(1/2,-1/2,-2)$],[$(0,0,1)$],[20],
[3],[$(1/2,-1,0)$],[$(0,1,0)$],[5],
[4],[$(0,1,-1)$],[$(0,-1,0)$],[3],
[5],[$(0,1,3/2)$],[$(0,-1,0)$],[2],
[6],[$(-1,1/2,1/2)$],[$(1,0,0)$],[5],
[7],[$(0,-1/2,2)$],[$(0,0,-1)$],[20]))
#align(center,box(width:140mm,height:67mm)[
#place(top+left,polygon((35mm,20mm),(35mm,60mm),(57mm,52mm),(57mm,12mm),fill:rgb("#e0f1ed"),stroke:0.7pt+sea))
#place(top+left,polygon((35mm,20mm),(35mm,60mm),(13mm,52mm),(13mm,12mm),fill:rgb("#bcded8"),stroke:0.7pt+sea))
#place(top+left,polygon((35mm,20mm),(57mm,12mm),(35mm,4mm),(13mm,12mm),fill:rgb("#f5f9f8"),stroke:0.7pt+sea))
#place(top+left,line(start:(46mm,51mm),end:(37.75mm,48mm),stroke:1.2pt+rust))
#place(top+left,polygon((37.75mm,48mm),(39.97mm,50.115mm),(40.81mm,47.805mm),fill:rust))
#place(top+left,dx:45mm,dy:50mm,circle(radius:1mm,fill:rust))
#place(top+left,dx:49mm,dy:49mm,text(size:10pt,weight:"bold")[1])
#place(top+left,line(start:(24mm,46mm),end:(32.25mm,43mm),stroke:1.2pt+rust))
#place(top+left,polygon((32.25mm,43mm),(29.189999999999998mm,42.805mm),(30.03mm,45.115mm),fill:rust))
#place(top+left,dx:23mm,dy:45mm,circle(radius:1mm,fill:rust))
#place(top+left,dx:19mm,dy:44mm,text(size:10pt,weight:"bold")[4])
#place(top+left,line(start:(24mm,21mm),end:(32.25mm,18mm),stroke:1.2pt+rust))
#place(top+left,polygon((32.25mm,18mm),(29.189999999999998mm,17.805mm),(30.03mm,20.115000000000002mm),fill:rust))
#place(top+left,dx:23mm,dy:20mm,circle(radius:1mm,fill:rust))
#place(top+left,dx:19mm,dy:19mm,text(size:10pt,weight:"bold")[5])
#place(top+left,line(start:(40.5mm,10mm),end:(40.5mm,17.5mm),stroke:1.2pt+rust))
#place(top+left,polygon((40.5mm,17.5mm),(41.55mm,15.100000000000001mm),(39.45mm,15.100000000000001mm),fill:rust))
#place(top+left,dx:39.5mm,dy:9mm,circle(radius:1mm,fill:rust))
#place(top+left,dx:41.5mm,dy:8mm,text(size:10pt,weight:"bold")[7])
#place(top+left,dx:10mm,dy:62mm,box(width:50mm,align(center,text(size:10pt,fill:sea)[Positive coordinate faces])))
#place(top+left,polygon((83mm,52mm),(83mm,12mm),(105mm,20mm),(105mm,60mm),fill:rgb("#e0f1ed"),stroke:0.7pt+sea))
#place(top+left,polygon((127mm,52mm),(127mm,12mm),(105mm,20mm),(105mm,60mm),fill:rgb("#bcded8"),stroke:0.7pt+sea))
#place(top+left,polygon((105mm,4mm),(127mm,12mm),(105mm,20mm),(83mm,12mm),fill:rgb("#f5f9f8"),stroke:0.7pt+sea))
#place(top+left,line(start:(116mm,12mm),end:(116mm,19.5mm),stroke:1.2pt+rust))
#place(top+left,polygon((116mm,19.5mm),(117.05mm,17.1mm),(114.95mm,17.1mm),fill:rust))
#place(top+left,dx:115mm,dy:11mm,circle(radius:1mm,fill:rust))
#place(top+left,dx:117mm,dy:10mm,text(size:10pt,weight:"bold")[2])
#place(top+left,line(start:(121.5mm,34mm),end:(113.25mm,31mm),stroke:1.2pt+rust))
#place(top+left,polygon((113.25mm,31mm),(115.47mm,33.115mm),(116.31mm,30.805mm),fill:rust))
#place(top+left,dx:120.5mm,dy:33mm,circle(radius:1mm,fill:rust))
#place(top+left,dx:124.5mm,dy:32mm,text(size:10pt,weight:"bold")[3])
#place(top+left,line(start:(88.5mm,39mm),end:(96.75mm,36mm),stroke:1.2pt+rust))
#place(top+left,polygon((96.75mm,36mm),(93.69mm,35.805mm),(94.53mm,38.115mm),fill:rust))
#place(top+left,dx:87.5mm,dy:38mm,circle(radius:1mm,fill:rust))
#place(top+left,dx:83.5mm,dy:37mm,text(size:10pt,weight:"bold")[6])
#place(top+left,dx:80mm,dy:62mm,box(width:50mm,align(center,text(size:10pt,fill:sea)[Negative coordinate faces])))
])
#text(size:10pt,fill:sea)[*Figure 2.* Opposite views of one grasp. Each view shows only the contacts on the three visible faces. The arrows show inward directions, with lengths independent of preload. The right view has the negative $z$ face on top.]

== Why sliding the ball cannot give a tetrahedron
Every inscribed ball in this box touches only face interiors. Its contact directions therefore belong to $plus.minus e_1,plus.minus e_2,plus.minus e_3$. In a positive balance the two signs of every used axis must occur with equal total weight. Spanning all three axes in such a balance requires at least six directions. Four radial contacts can never give the tetrahedral case, even in a cube. This rules out a universal reduction by moving the ball alone.

#next[4.13   /   EXACT VERIFICATION][From a preload to arbitrary loads]
Write $W$ for the matrix with columns $(n_i,p_i times n_i)$ about the origin. For a signed coefficient vector $a=(a_1,...,a_7)$ let $W a=(F,M)$, with resultant force $F$ and moment $M$. Computing each cross product in the table gives
$ F = (a_6-a_1, a_3-a_4-a_5, a_2-a_7), $
$ M = ((a_7-a_2)/2-a_4+(3a_5)/2, (3a_1-a_2+a_6)/2, (a_3-a_6)/2). $
The listed weights $lambda=(5,20,5,3,2,5,20)$ give zero force. The three moments are $-3+3$, $(15-20+5)/2$ and $(5-5)/2$, also zero.

== Full rank by signed synthesis
Given any force $F=(F_x,F_y,F_z)$ and moment $M=(M_x,M_y,M_z)$, first set $a_7=0$ and $a_2=F_z$. Solve the first force equation together with the second moment equation.
$ a_1=(2 M_y+F_z-F_x)/4, quad a_6=F_x+a_1. $
Then the last moment equation and the second force equation give
$ a_3=2M_z+a_6, quad B=a_3-F_y=a_4+a_5. $
The first moment equation now gives
$ a_5=(2M_x+F_z+2B)/5, quad a_4=B-a_5. $
Substitution returns the prescribed wrench. The first six columns therefore already span the six-space. This computation is exact.

== Strictly positive strengths
Choose the target to be the negative of the external wrench. For any real $t$ greater than both zero and all seven values $-a_i/lambda_i$, the vector $a+t lambda$ has strictly positive entries and $W(a+t lambda)=W a$. Thus the seven physical contacts balance any external load. #h(1fr) $square$

#note[*Formal certificate.* In Lean, #raw("boxPoint_flat") checks the open-face conditions, #raw("boxLoad_balance") proves positivity and zero resultant, and #raw("boxLoad_spans") constructs the signed right inverse above. The theorem #raw("box_explicit_seven") combines legality and form closure. Table rows 1 through 7 correspond to indices 0 through 6 in Lean.]

#next[5   /   CONCLUSION AND SUPPLEMENT][5. Conclusion]
A boundary potential and a finite selection argument recover four fingers in the plane. In space the strict hemisphere test permits a coplanar balance, and the triangle and diameter arguments complete the seven-finger proof under the stated charts.

== Scope beyond convex bodies
The proof in §4.12 uses supporting planes of a convex body. Extending the ball perturbation method to arbitrary reentrant vertices would require a contact law there and a proof that the perturbed normals are legal. This limitation is specific to that method.

An independent Lean argument for #raw("polyhedron_seven") selects contacts entirely in open faces. Its model requires a nonempty compact body equal to the closure of its interior. Outside finitely many edge lines each boundary point is locally a halfspace with an inward unit normal from a finite set. This includes nonconvex polyhedra satisfying these conditions. No vertex contact is needed.

= 6. Supplemental material
The mathematical exposition above is self-contained. The following links connect its main steps to the LeanSolid formalization. The project site follows the current library. The original proofs are linked at revision 1485a38. The new explicit witness and review record have separate links to the maintained files.

#let base="https://github.com/AI4Solid/LeanSolid/blob/1485a38/"
#let module(name,caption)=web(base+"LeanSolid/RigidBody/Grasping"+name+".lean",caption)
#note[*LeanSolid online* \
#web("https://ai4solid.github.io/LeanSolid/")[Project home]  ·  #web("https://ai4solid.github.io/LeanSolid/LandmarkResults/")[Landmark Results]  ·  #web("https://ai4solid.github.io/LeanSolid/TheoremExplorer/")[Theorem Explorer]]

== From the mathematical text to the formal proof
- *Planar route, §3.* #module("Disk")[Constant potential and disk rigidity] and #module("Four")[four-contact selection].
- *Spatial geometry, §4.* #module("Box")[The rectangular box], #module("Tilt")[nearest-boundary perturbations] and #module("Spin")[radial uniqueness].
- *Selection, §4.* #module("RankGap")[The two hyperplanes], #module("MomentFacet")[the triangle] and #module("Collapse")[the diameter].
- *Final statement.* #module("BoundaryCharts")[Surface and edge assumptions] and the #web(base+"LandmarkResults/GeometryOfGrasping/SevenFingers.lean")[short Lean replay]. Search for #raw("seven_of_piecewise_smooth") in the explorer.

#let current="https://github.com/AI4Solid/LeanSolid/blob/main/"
- *Additional results.* #module("Degenerate")[Degenerate cap], #module("PolySeven")[open-face proof] and #web(current+"LeanSolid/RigidBody/GraspingBoxWitness.lean")[explicit box witness]. The convex derivation of §4.12 and the quartic local example are mathematical supplements. The Lean proofs for the polyhedral case and the compact cap use the separate arguments indicated above.

#next[6   /   SUPPLEMENT][Acknowledgements]
We thank *Claude Code (Opus 5.5)* for reviewing the mathematical exposition in the first PDF and suggesting revisions. The review identified an incorrect justification of uniqueness in the exchange argument and requested a more explicit two-step limit. It also supplied the quartic surface in §4.02, the geometric argument for convex polyhedra and the seven rational contacts and weights in §4.13.

The review covered the written proof and its comparison with the original article. It did not examine the Lean implementation. The exact verification of the proposed grasp was carried out separately for Revision 2.

#web(current+"LandmarkResults/GeometryOfGrasping/Reviews/Review-001.md")[Review 001]  ·  #web(current+"LandmarkResults/GeometryOfGrasping/Reviews/Response-001.md")[Point-by-point response]

== Author contributions and AI disclosure
*Siyuan Song* selected the original article, directed the project, defined its scope and completion criteria, and guided the investigation of gaps in the published argument.

*OpenAI ChatGPT (Codex)* explored alternative proof strategies, constructed the box example, developed intermediate lemmas and implemented the proofs in Lean 4. Its mathematical contributions include the potential argument for Theorem 1 and the treatment of degenerate balances in Theorem 3. It also drafted this note and prepared Figures 1 and 2.

#note[*Review status.* Siyuan Song briefly reviewed the initial note. Neither version has undergone peer review. AI cross-checking and formal verification are separate from human peer review. Please contact the corresponding author with any questions, corrections or requests for discussion.]

The Lean kernel checked the formal proofs under their stated assumptions. That check does not extend to this written exposition.

== Correspondence and use
*Correspondence* #h(4pt) #mail
#v(2mm)

#text(size:10pt)[© 2026 Siyuan Song. Permission is granted to read, download, copy and share this note unchanged for personal study, teaching and noncommercial research with attribution and this notice intact. For republication, translation, adaptation for publication or commercial distribution, please contact #mail for permission. This notice concerns this teaching note only. The cited works and LeanSolid code retain their own terms.]

#pagebreak()
#tag[7   /   BIBLIOGRAPHY]
= 7. References <refs>
#let doi(s)=web("https://doi.org/"+s,"doi.org/"+s)
== Original article
*\[1\] X. Markenscoff, L. Ni and C. H. Papadimitriou* (1990). The Geometry of Grasping. #emph[The International Journal of Robotics Research] *9*(1), 61–74. \
#doi("10.1177/027836499000900102")

The planar proof appears on pp. 64–67. The spatial model, symmetry criterion and twelve-finger bound are on pp. 68–69. The strict halfspace definition appears on p. 69 and the perturbation lemmas and Theorem 3 on p. 70.

== Mathematical background
*\[2\] C. Davis* (1954). Theory of Positive Linear Dependence. #emph[American Journal of Mathematics] *76*(4), 733–746. \
#doi("10.2307/2372648")

Positive spanning and minimal dependence provide the background for §§2–3. The specific contact exchanges are proved in the text.

*\[3\] R. T. Rockafellar* (1970). #emph[Convex Analysis]. Princeton Mathematical Series, vol. 28. Princeton University Press, §11, Separation Theorems. \
#web("https://press.princeton.edu/books/paperback/9780691015866/convex-analysis")[Princeton University Press edition]

The finite-dimensional separation argument in §2 is used for both the planar potential and the spatial rigid velocity.

*\[4\] M. Nagumo* (1942). Über die Lage der Integralkurven gewöhnlicher Differentialgleichungen. #emph[Proceedings of the Physico-Mathematical Society of Japan, 3rd Series] *24*, 551–559. \
#doi("10.11429/ppmsj1919.24.0_551")

The tangency principle gives historical context for the direct distance proof of forward invariance in §4.

*\[5\] G. Strang and E. Herman* (2016). #emph[Calculus Volume 3]. OpenStax, §4.3, Partial Derivatives, “Equality of Mixed Partial Derivatives (Clairaut’s Theorem).” \
#web("https://openstax.org/books/calculus-volume-3/pages/4-3-partial-derivatives")[OpenStax, §4.3]

The equality of mixed partial derivatives yields the tangent symmetry used in §4. References 3 and 5 are expository sources.
