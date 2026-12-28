# Proof

> This package omits the external script described here.

Notation, the storage model, budgets, layers and φ are as in `target.md`. All entropies are in base q. For a vector v and T⊆V, v(T)=∑_{i∈T}v_i. For symmetric numbers b_ij, b(T) is the sum of b_ij over unordered pairs {i,j}⊆T. For r≥0 write c_r=r(r+1)/2.

**Conventions on φ.** For x≥0, φ(x)=max_{r≥0}(rx−c_r) is attained at r=⌊x⌋, so φ is linear on each interval [m,m+1] with slope m, φ(m)=m(m−1)/2, and φ≥0. Hence for a_i≥0, R>0 with a_i≤R, the conditions "B_T≥0 and B_T≥r·a(T)−c_rR for 1≤r≤|T|" are equivalent to

  B_T ≥ Rφ(a(T)/R), (0)

because a(T)/R≤|T|, so the maximum is attained at some r≤|T|, and r=0 contributes 0≤B_T.

We call the conditions on (a,R) in statement (ii) simply *the conditions*. They force R≥a_i≥0.

## 1. The subset inequality

### 1.1 Ordered repair inequality for an arbitrary file law

A *repair system* on a finite ordered node set {1<…<m}, m≥1, is a random vector W=(W_1,…,W_m) with finitely many values, together with functions S_ij=S_ij(W_i) for i≠j, such that for every j the messages (S_ij)_{i≠j} determine W_j on the support of W. The law of W is arbitrary. Put

  A=∑_iH(W_i), E=H(W), B=∑_{i<j}H(S_ij).

**Proposition 1.** For every repair system and every integer r≥1, B + (r(r−1)/2)A ≥ (r(r+1)/2)E.

This inequality and the proof below are due to C. Tian (arXiv:2611.40189v2, Section 4), who states it for 1≤r≤n−1. The proof is reproduced in full because we need it for nonuniform laws, unequal lengths and conditioned subsystems. It uses only the repair property.

Let W_{>i}=(W_{i+1},…,W_m). For a finite random variable Z on the same space, a subscript Z on A, E, B means that each entropy is conditioned on Z.

**Lemma 2.** E_Z + ∑_{i<j}H(S_ij | W_{>i},Z) ≤ B_Z.

*Proof.* Fix j. The nodes after j determine S_ij for i>j, so (W_{>j},(S_ij)_{i<j}) determines W_j. By the chain rule, adding senders in descending order,

 H(W_j|W_{>j},Z) = ∑_{i<j} I(W_j; S_ij | W_{>j},(S_aj)_{i<a<j},Z).

The term for i equals H(S_ij | W_{>j},(S_aj)_{i<a<j},Z) − H(S_ij | W_{>j},(S_aj)_{i<a<j},W_j,Z). The first entropy is at most H(S_ij|Z). In the second, all conditioning variables other than Z are functions of W_{>i}, since W_{>i} contains W_j, W_{>j} and each W_a with i<a<j. So the second entropy is at least H(S_ij|W_{>i},Z). Sum over i<j and over j, and use ∑_jH(W_j|W_{>j},Z)=H(W|Z)=E_Z. ∎

**Lemma 3.** There is a finite random variable Y, jointly distributed with W, with A_Y≤E, E_Y≥2E−A and B_Y≤B−E.

*Proof.* Given W=(w_1,…,w_m), draw Y_1,…,Y_m independently, Y_i from the conditional law of W_{>i} given W_i=w_i, and let Y=(Y_1,…,Y_m). The law of W is unchanged, and (W_i,Y_i) has the same law as (W_i,W_{>i}) for each i. Therefore:

- A_Y ≤ ∑_iH(W_i|Y_i) = ∑_iH(W_i|W_{>i}) = E.
- H(Y|W)=∑_iH(Y_i|W_i), so I(W;Y) ≤ ∑_i[H(Y_i)−H(Y_i|W_i)] = ∑_iI(W_i;W_{>i}) = A−E. Hence E_Y=E−I(W;Y)≥2E−A.
- S_ij is a function of W_i, so (S_ij,Y_i) has the law of (S_ij,W_{>i}). Hence B_Y ≤ ∑_{i<j}H(S_ij|Y_i) = ∑_{i<j}H(S_ij|W_{>i}) ≤ B−E, by Lemma 2 with Z constant. ∎

*Proof of Proposition 1.* Induct on r. For r=1, Lemma 2 with Z constant gives B≥E. Assume the statement for r and every repair system. Take Y from Lemma 3. For each value y of positive probability, the law of W given Y=y, with the same functions S_ij, is again a repair system, because its support is contained in that of W. Averaging the inequality for r over y gives

 B_Y+(r(r−1)/2)A_Y ≥ (r(r+1)/2)E_Y.

The coefficients are nonnegative, so Lemma 3 yields B−E+(r(r−1)/2)E ≥ (r(r+1)/2)(2E−A), that is

 B+(r(r+1)/2)A ≥ [r(r+1)+1−r(r−1)/2]E = ((r+1)(r+2)/2)E. ∎

### 1.2 The inequality for every subset

Take any exact-repair code, put the uniform law on 𝓜, and let N be a block length. Put

 a_i=H(W_i)/N, F_0=log_q|𝓜|/N, R=a(V)−F_0, b_ij=(H(S_ij)+H(S_ji))/(2N).

Any n−1 nodes determine the file and the file determines all words, so F_0=H(W_V)/N, and F_0≤a(V)−a_i for every i. Thus

  a_i ≤ R for every i∈V. (1)

**Proposition 4.** For every T⊆V and every integer r≥1, b(T) ≥ r·a(T) − c_rR.

The set T need not belong to ℒ.

*Proof.* If T=∅ the claim is 0≥−c_rR, true since R≥0. Let T≠∅ and fix a value w of the words outside T with positive probability. Under the conditional law given w, the messages S_ij with i∉T are constants. So for j∈T the messages S_ij with i∈T∖{j} determine W_j: the nodes of T form a repair system. Their joint law given w is uniform on its support: the files consistent with w are equally likely, and two different such files give different words (W_i)_{i∈T}, because W_V determines the file and the words outside T agree. The law of a single W_i given w may still be nonuniform. For example, let n=4, q=2, let the four files have the words 0000, 0110, 1010, 0011, and let every message be the full stored symbol. Any three coordinates distinguish the four words. Given that the fourth symbol is 0, the first three are 000, 011 or 101 with probability 1/3 each, so the first symbol is 0 with probability 2/3. Proposition 1 assumes nothing about the law, so it applies. Apply Proposition 1 to an ordering of T and to the reversed ordering, average the two results, and then average over w:

 (1/2)∑_{i≠j∈T}H(S_ij|W_{V∖T}) + (r(r−1)/2)∑_{i∈T}H(W_i|W_{V∖T}) ≥ c_rH(W_T|W_{V∖T}).

Dropping the conditioning on the left can only increase that side. On the right, H(W_T|W_{V∖T})=H(W_V)−H(W_{V∖T}) ≥ N(F_0−a(V∖T)) = N(a(T)−R). Dividing by N,

 b(T) ≥ c_r(a(T)−R) − (r(r−1)/2)a(T) = r·a(T) − c_rR. ∎

(Proposition 1 holds for all r≥1, so r=|T| needs no separate argument. For |T|≥2 it also follows from r=|T|−1, since the difference of the two right-hand sides is a(T)−|T|R≤0 by (1).)

## 2. Limits: what achievability implies, for every ℒ containing V

**Proposition 5.** Let ℒ∋V be arbitrary and let ((α_i),(B_T),F) be q-achievable for some q≥2. Then there are real a_i, R and b_ij=b_ji≥0 (i≠j) with

- 0≤a_i≤α_i, a_i≤R and F=a(V)−R;
- b(T)≤B_T for every T∈ℒ;
- b(T)≥r·a(T)−c_rR for **every** T⊆V and every r≥1.

In particular (a,R) satisfies the conditions.

*Proof.* For k≥1 take a code for ε=1/k with block length N_k and form a^k, b^k, F_0^k as in 1.2. A word of length ℓ over q symbols has entropy at most ℓ. So a_i^k≤α_i+1/k, F_0^k≥F−1/k, and b^k(T)≤B_T+1/k for T∈ℒ. Since V∈ℒ and all b_ij^k≥0, every single b_ij^k is at most B_V+1. Also 0≤F_0^k≤a^k(V). So all these numbers are bounded, and along a subsequence a^k→a, b_ij^k→b_ij for every pair, and F_0^k→F*≥F. Put R*=a(V)−F*. By (1) and Proposition 4, a_i≤R* and b(T)≥r·a(T)−c_rR* for all T and r, and also a_i≤α_i and b(T)≤B_T for T∈ℒ. Now put R=a(V)−F. Then R≥R*, so a_i≤R, and the lower bounds on b(T) remain true because −c_rR≤−c_rR*. ∎

This is the "only if" half of (ii). It holds for every ℒ containing V and every q.

## 3. Total unimodularity suffices: (i)⇒(ii) and part (a)

Assume the incidence matrix of ℒ is totally unimodular.

**Integral vertices (Hoffman–Kruskal).** Let P={z∈ℝ^V : l_i≤z_i≤u_i (i∈V), λ_T≤z(T)≤μ_T (T∈ℒ)} with integers l_i,u_i,λ_T,μ_T. If P≠∅, then P is a polytope, and each vertex is the unique solution of n linearly independent tight equations whose left-hand sides are rows of the incidence matrix or unit vectors. Expanding along the unit rows, the determinant of this system is ± the determinant of a square submatrix of the incidence matrix (or ±1), hence ±1. By Cramer's rule the vertex is integral.

**Traffic of layers.** If z∈{0,1}^V is the indicator of S≠∅, the layer on S has storage z, file size z(V)−1, and traffic φ(z(T)) in T.

### 3.1 The "if" half of (ii)

Let (a,R) satisfy the conditions. If R=0 then a=0 and F=0, and the code with one file and no storage works for every ε. Let R>0 and x=a/R∈[0,1]^V. Then x(V)=1+F/R≥1. Consider

 P={z : 0≤z_i≤1, ⌊x(T)⌋≤z(T)≤⌈x(T)⌉ for T∈ℒ}.

It contains x, so x=∑_kλ_kz_k with λ_k>0, ∑λ_k=1 and vertices z_k∈{0,1}^V, the indicators of distinct sets S_k. Since V∈ℒ, |S_k|=z_k(V)≥⌊x(V)⌋≥1, so every S_k is nonempty. For T∈ℒ all z_k(T) lie in [⌊x(T)⌋,⌈x(T)⌉], where φ is linear, so ∑_kλ_kφ(z_k(T))=φ(x(T)).

Give layer S_k weight λ_kR. The weighted totals are: storage Rx=a; file size R(x(V)−1)=F; traffic Rφ(x(T))≤B_T for T∈ℒ, by (0). For a positive integer N superpose ⌊Nλ_kR⌋ copies of the layer S_k for each k. The storage at node i is at most Na_i≤Nα_i, the traffic in T∈ℒ is at most NB_T, and the file size is at least NF−∑_k(|S_k|−1)≥NF−n2^n. For N≥n2^n/ε this meets the requirement for ε. It works over any alphabet size q≥2. With Proposition 5 this proves (i)⇒(ii).

### 3.2 Part (a), integral data

Let a_i, R, F be integers satisfying the conditions. If R=0, then a=0 and F=0, and the empty superposition works. Let R≥1, and fix L_T=⌊a(T)/R⌋, U_T=⌈a(T)/R⌉ for T∈ℒ.

*Claim.* Let ρ≥1 be an integer and let a' be an integral vector with 0≤a'_i≤ρ and ρL_T≤a'(T)≤ρU_T for T∈ℒ. Then there is z∈{0,1}^V with L_T≤z(T)≤U_T for T∈ℒ such that a'−z satisfies the same hypotheses with ρ−1 in place of ρ.

*Proof.* Let P' be the set of z with

 max(0,a'_i−ρ+1) ≤ z_i ≤ min(1,a'_i) (i∈V),
 max(L_T, a'(T)−(ρ−1)U_T) ≤ z(T) ≤ min(U_T, a'(T)−(ρ−1)L_T) (T∈ℒ).

The point a'/ρ lies in P'. Indeed 0≤a'_i/ρ≤min(1,a'_i), and a'_i/ρ≥a'_i−ρ+1 is equivalent to a'_i(ρ−1)/ρ≤ρ−1, which holds since a'_i≤ρ. Also L_T≤a'(T)/ρ≤U_T, and a'(T)−a'(T)/ρ=(ρ−1)a'(T)/ρ lies between (ρ−1)L_T and (ρ−1)U_T. All bounds are integers, so P' has an integral vertex z. It is a 0-1 vector, and the inequalities defining P' give 0≤a'_i−z_i≤ρ−1 and (ρ−1)L_T≤(a'−z)(T)≤(ρ−1)U_T. ∎

Start with a'=a, ρ=R; the hypotheses hold because 0≤a_i≤R. Apply the claim R times. The final vector has all entries between 0 and 0, so a=z_1+…+z_R with 0-1 vectors satisfying L_T≤z_k(T)≤U_T for T∈ℒ. For T=V we have L_V=⌊1+F/R⌋≥1, so each z_k is the indicator of a nonempty set S_k. The superposition of the R layers S_k has storage length exactly a_i at node i and file size a(V)−R=F. Its traffic in T∈ℒ is ∑_kφ(z_k(T))=Rφ(a(T)/R)≤B_T, since φ is linear on [L_T,U_T], and by (0). It is an exact-repair code with block length 1: removing one node removes at most one symbol from each layer, which the parity relation restores (for |S_k|=1 the symbol is constant), and the same relation gives repair.

### 3.3 Part (a), rational data

If α_i, B_T, F are rational and the conditions can be satisfied, they form a feasible system of finitely many linear equations and weak inequalities in (a,R) with rational coefficients, so there is a rational solution (a,R). Choose a positive integer N with all Na_i, NR, NF integral. Then (Na,NR,NF) satisfies the conditions for budgets Nα_i, NB_T. By 3.2 a superposition of NR layers has file size NF, storage length Na_i≤Nα_i, and traffic at most NB_T in each T∈ℒ. This proves (a).

## 4. The obstruction when (i) fails: part (b)

Assume the incidence matrix is not totally unimodular. Its entries are 0 and 1, so some square submatrix M has integer determinant with |det M|≥2. Let T_1,…,T_k∈ℒ be its rows (the *selected rows*) and C⊆V, |C|=k, its columns. The matrix M^{-1} is not integral, since otherwise det M·det M^{-1}=1 would be a product of two integers with |det M|≥2. So there is an integer vector u (a unit vector) with y=M^{-1}u not integral. Let x_i=y_i−⌊y_i⌋ for i∈C and x_i=0 for i∉C. Then

- x is rational, 0≤x_i<1 for all i, and x≠0;
- Mx_C=u−M⌊y⌋ is integral, so x(T_l) is a nonnegative integer for every selected row.

Let s=x(V)>0.

**s>1.** If s<1, each x(T_l) is an integer in [0,s], so it is 0. Then Mx_C=0 and x=0, a contradiction. If s=1, each x(T_l) is 0 or 1. If it is 0, T_l contains no element of the support X={i:x_i>0}; if it is 1, T_l contains all of X. So the columns of M indexed by X are equal. But |X|≥2, because every x_i<1 and the sum is 1. Then M is singular, a contradiction.

**Data.** Put α_i=x_i, B_T=φ(x(T)) for T∈ℒ, and F=s−1. All are rational, α_i,B_T≥0 and F>0. The conditions hold with a=x and R=1, by the definition of φ.

**Claim.** This triple is not q-achievable for any q≥2.

Suppose it is, for some q. Take a, R, b from Proposition 5.

### 4.1 Forced equality: R=1 and a=x

From F=a(V)−R we get a(V)=s−1+R. Since a≤x, this gives R≤1 and ∑_i(x_i−a_i)=1−R, with all terms x_i−a_i≥0.

*Case ⌊s⌋=r≥2.* As V∈ℒ, rs−c_r=φ(s)≥b(V)≥r·a(V)−c_rR=r(s−1+R)−c_rR. Hence 0≥(c_r−r)(1−R)=(r(r−1)/2)(1−R), so R≥1. Thus R=1 and a=x.

*Case 1<s<2.* For a selected row T, x(T) is an integer in [0,s], so it is 0 or 1, and B_T=φ(x(T))=0. If x(T)=0, then a(T)=0. If x(T)=1, then 0≥b(T)≥a(T)−R gives a(T)≤R, while a(T)≥x(T)−(1−R)=R. In both cases a(T)=R·x(T). Also a_i=0 for i∉C since α_i=0. Therefore Ma_C=R·Mx_C, so a_C=Rx_C and a=Rx. Then s−1+R=a(V)=Rs, that is (R−1)(s−1)=0. As s>1, R=1 and a=x.

So from now on

  b(T)≥φ(x(T)) for every T⊆V, with equality for every T∈ℒ. (2)

(The value r=0 in φ is covered by b≥0.)

### 4.2 Row identities

Let T be a selected row and m=x(T), an integer ≥0.

**(A)** For i∈T: ∑_{j∈T, j≠i}b_ij=(m−1)x_i.

If m=0, then x_i=0 and b(T)=φ(0)=0, so both sides are 0. Let m≥1. Then m−x_i∈(m−1,m], and φ has slope m−1 on [m−1,m], so by (2)

 ∑_{j∈T,j≠i}b_ij = b(T)−b(T∖{i}) ≤ φ(m)−φ(m−x_i) = (m−1)x_i.

Summing the left side over i∈T gives 2b(T)=2φ(m)=m(m−1), and summing the right side gives (m−1)m. So equality holds for each i.

**(B)** For i∉T: ∑_{j∈T}b_ij=m·x_i.

As x_i∈[0,1), φ(m+x_i)=φ(m)+m·x_i, and by (2)

 ∑_{j∈T}b_ij = b(T∪{i})−b(T) ≥ φ(m+x_i)−φ(m) = m·x_i.

For the reverse, split V into T and V∖T:

 φ(s)=b(V)=b(T)+b(V∖T)+∑_{i∉T}∑_{j∈T}b_ij ≥ φ(m)+φ(s−m)+m(s−m).

With r=⌊s⌋ we have ⌊s−m⌋=r−m≥0, and the right side is

 m(m−1)/2+(r−m)(s−m)−(r−m)(r−m+1)/2+m(s−m) = r(s−m)−(r²−2rm+r)/2 = rs−r(r+1)/2 = φ(s).

So equality holds throughout, and in particular in each of the lower bounds for i∉T. The case m=0 is included.

**(C)** If x_j=0, then b_ij=0 for every i≠j. Indeed b(V∖{j})≥φ(s−x_j)=φ(s)=b(V), so ∑_{i≠j}b_ij≤0, and all b_ij≥0.

### 4.3 Contradiction

Define the V×V matrix D by D_ij=b_ij−x_ix_j for i≠j and D_ii=x_i−x_i². For a selected row T with x(T)=m and any i∈V,

- if i∈T, ∑_{j∈T}D_ij=(m−1)x_i+x_i−x_i·m=0 by (A);
- if i∉T, ∑_{j∈T}D_ij=m·x_i−x_i·m=0 by (B).

If j∉C then x_j=0, so D_ij=0 for all i: by (C) for i≠j, and trivially for i=j. Hence ∑_{j∈T_l∩C}D_ij=0 for each l=1,…,k and each i. In other words, M annihilates the vector (D_ij)_{j∈C}. Since M is invertible, D_ij=0 for all i∈V and j∈C. In particular x_i−x_i²=D_ii=0 for i∈C, so every x_i is 0 or 1. As x_i<1, this gives x=0, a contradiction. This proves the claim, and with it part (b): Proposition 5 already covers arbitrary nonlinear codes and limits of codes, for every q≥2. ∎

## 5. Conclusion

Section 3 gives (i)⇒(ii) and part (a). If (i) fails, Section 4 gives a triple which satisfies the conditions but is not q-achievable for any q, so (ii) fails. This is (ii)⇒(i), and it proves part (b). ∎

## Finite checks

The external script tests the statement and its steps on small cases; the proof above does not depend on it. In exact rational arithmetic it checks:

- the triangle example (three nodes, all pairs budgeted at 0), the four-node star, and the three-node path;
- all 8 families for n=3 and all 1024 for n=4 that consist of V and any collection of subsets of size 2 to n−1. For the 1+791 families that are not totally unimodular, the linear constraints of Proposition 5 are infeasible at the data of Section 4, for every vector x that arises from a unit vector u and any square submatrix with |det|>1. Each infeasibility rests on an exact Farkas certificate; a certificate found for one family is reused for the larger families that contain the budgets it uses;
- for the 7+233 totally unimodular families, every integer R∈{1,2,3} and every integral a with 0≤a_i≤R and a(V)≥R, there are R nonempty layers with storage a and traffic Rφ(a(T)/R) in each T∈ℒ. The value R=0 is not part of this test: it forces a=0, and then the empty superposition of 3.2 has zero storage and zero traffic.

In floating point, it also tests Proposition 4 and Lemma 3 on sample codes with nonuniform file laws.

## References

- C. Tian, *Exact Storage–Repair-Bandwidth Tradeoff for (n, k, d = k) Exact-Repair Regenerating Codes*, arXiv:2611.40189v2, 2026. Source of Proposition 1 and its proof.
- A. J. Hoffman and J. B. Kruskal, *Integral boundary points of convex polyhedra*, 1956. Source of the integrality statement in Section 3, proved above.
- C. Tian, B. Sasidharan, V. Aggarwal, V. A. Vaishampayan and P. V. Kumar, *Layered exact-repair regenerating codes via embedded error correction and block designs*, IEEE Trans. Inform. Theory 61 (2015). Source of layered codes in the homogeneous case.
