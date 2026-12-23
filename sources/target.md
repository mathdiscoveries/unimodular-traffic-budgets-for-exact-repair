# Exact statement

The problem is self-posed, so there is no published conjecture to quote.

## Definitions

Storage model. Fix an integer n≥2 and the node set V={1,…,n}. Fix an integer q≥2 and an alphabet of q symbols, identified with the integers modulo q. An exact-repair code (with reconstruction degree and repair degree both n−1) consists of a finite nonempty set 𝓜 of files and the following maps, all deterministic and otherwise arbitrary, so they may be nonlinear. Node i stores a word W_i, a function of the file, of integer length ℓ_i≥0 in q-ary symbols. For every i∈V, the words stored at the n−1 nodes other than i determine the file. For every ordered pair (i,j) of distinct nodes there is a message S_ij, a function of W_i, of integer length β_ij≥0 in q-ary symbols, which node i sends when node j fails. For every j, the n−1 messages S_ij with i≠j determine W_j exactly. The file size is log_q|𝓜|, and the storage length of node i is ℓ_i.

Internal traffic. For T⊆V, the internal traffic of the code in T is (1/2)∑β_ij, summed over all ordered pairs (i,j) of distinct nodes with both i and j in T. It counts one repair of every node. If all messages have the same length β, it equals β|T|(|T|−1)/2. It is 0 when |T|≤1.

Budgets and achievability. Let ℒ be a family of subsets of V that contains V. A budget triple consists of real numbers α_i≥0 for i∈V (individual storage budgets), real numbers B_T≥0 for T∈ℒ (internal traffic budgets), and a real number F≥0 (file rate). The triple is q-achievable if for every ε>0 there are a positive integer N, called the block length, and an exact-repair code over the alphabet of size q whose file size is at least N(F−ε), whose storage length at each node i is at most N(α_i+ε), and whose internal traffic in each T∈ℒ is at most N(B_T+ε). Thus rates and budgets are normalized by a common block length, and limits of codes are allowed. A code has block length 1 when its lengths are compared with the budgets without rescaling.

Incidence matrix. The incidence matrix of ℒ has one row for each T∈ℒ and one column for each i∈V. The entry in row T and column i is 1 if i∈T and 0 otherwise. A matrix is totally unimodular if the determinant of each of its square submatrices is −1, 0 or 1.

Single-parity layers. For a nonempty S⊆V, the single-parity layer on S is the following code. Its file consists of |S|−1 independent symbols modulo q. The nodes of S store, one symbol each, these |S|−1 symbols and their sum modulo q. Nodes outside S store nothing. When a node of S fails, every other node of S sends it its stored symbol, and no other message is sent. The layer has file size |S|−1, uses one symbol of storage at each node of S, and has internal traffic |S∩T|(|S∩T|−1)/2 in every T⊆V. If |S|=1, the single stored symbol is a constant, still counted as one symbol of storage, and the file size is 0. A superposition of independent layers uses an independent file for each layer and concatenates the stored words and the messages. File sizes, storage lengths and traffic then add. Repeated sets S are allowed, and the empty superposition is the code with a single file and no storage.

Auxiliary function used in testing. For real x≥0 put φ(x)=max_{r≥0}(rx−r(r+1)/2), the maximum being over integers r≥0. This is the piecewise-linear function with φ(m)=m(m−1)/2 at every integer m≥0. For a proposed vector (a_i) and a number R>0, tests compare the traffic budget B_T with Rφ(∑_{i∈T}a_i/R) in each group T∈ℒ. For a given code, they compare its normalized storage and message entropies, measured in base q, with the same quantities.

## Theorem

Let n≥2 be an integer, let V={1,…,n}, and let ℒ be any family of subsets of V with V∈ℒ. The following are equivalent.
(i) The incidence matrix of ℒ is totally unimodular.
(ii) For every integer q≥2 and all real numbers α_i≥0 (i∈V), B_T≥0 (T∈ℒ) and F≥0, the triple ((α_i),(B_T),F) is q-achievable if and only if there are real numbers a_i (i∈V) and R such that 0≤a_i≤α_i and a_i≤R for every i∈V, F=∑_{i∈V}a_i−R, and B_T≥r∑_{i∈T}a_i−r(r+1)R/2 for every T∈ℒ and every integer r with 1≤r≤|T|.
Moreover:
(a) Suppose (i) holds, and let q≥2. If a_i, R and F are integers satisfying the conditions in (ii), then a superposition of R independent single-parity layers over the alphabet of size q is an exact-repair code with block length 1, file size exactly F, storage length exactly a_i at each node i, and internal traffic at most B_T in every T∈ℒ. If the α_i, B_T and F are rational and the conditions in (ii) can be satisfied, then for some positive integer N a superposition of independent single-parity layers is a code with file size NF, storage length at most Nα_i at each node i, and internal traffic at most N·B_T in every T∈ℒ.
(b) Suppose (i) fails. Then there are rational α_i≥0, rational B_T≥0 and a rational F>0 for which the conditions in (ii) can be satisfied, but ((α_i),(B_T),F) is not q-achievable for any q≥2. This exclusion covers arbitrary nonlinear codes and limits of such codes.
