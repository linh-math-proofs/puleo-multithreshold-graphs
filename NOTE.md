# On Three Open Questions on Multithreshold Graphs

**Author:** Vo Hong Linh Le  
**Date:** November 2026  
**MSC 2020:** 05C62, 05C75

**Abstract.** We resolve Open Questions 2, 3, and 4 from Section 4 of G. J. Puleo, *Some results on multithreshold graphs*, *Graphs and Combinatorics* **36**(3) (2020), 913–919 (`arXiv:1905.00099`):
1. **Open Questions 2 and 3:** Letting $C_t$ ($t > 1$) denote the class of finite simple $(-1, 1, t)$-threshold graphs, we prove that $C_t \neq C_{t'}$ for all $1 < t < t'$. Thus **Open Question 3 has answer No** and **Open Question 2 has answer Yes** (there are $2^{\aleph_0}$ distinct classes $C_t$).
2. **Open Question 4:** Letting $G_m$ ($m \ge 2$) be the $2m^2$-vertex bipartite dominance graph of $[m]^2$, we show that $t(\overline{G_m}) = 2$ while $(m+1)/2 \le \Theta(G_m) \le 2m$. Thus $\Theta(G)$ is unbounded on $\{G : t(\overline{G}) = 2\}$ (**Open Question 4 has answer No**), and by complementation $\Theta(H)$ is likewise unbounded on $\{H : t(H) = 2\}$.

All three resolutions are formally verified in Lean 4 (`PuleoMultithreshold/ClassesCt.lean` and `PuleoMultithreshold/BoundednessOQ4.lean`).

---

# Part I. Pairwise Distinctness of the Classes $C_t$ (Open Questions 2 and 3)

**Background.** Motivated by R. E. Jamison's $50 problem asking whether $k$-threshold classes depend on the choice of thresholds for $k \ge 3$ [JS20; Pul20, §1], Puleo [Pul20] introduced the $3$-threshold classes $C_t$ ($t > 1$) with thresholds $(-1, 1, t)$, proved that infinitely (at least countably) many classes $C_t$ are distinct, and remarked (*loc. cit.*, §4) that *"it seems plausible that $C_t \neq C_{t'}$ whenever $t, t'$ are distinct real numbers exceeding $1$"*, posing Open Questions 2 and 3. Theorem I.1 confirms Puleo's prediction for all $1 < t < t'$.

**Theorem I.1.** *For all real numbers $1 < t < t'$ we have $C_t \neq C_{t'}$. Consequently $t \mapsto C_t$ is injective on $(1, \infty)$, answering Open Question 3 in the negative and Open Question 2 in the affirmative.*

## 0. Conventions

A *graph* is a finite simple graph $G=(V,E)$. For $t>1$, $C_t$ is the class of graphs that have a
*representation* $r:V\to\mathbb R$ with, for all distinct $u,v$,
$$uv\in E\iff s(u,v):=r(u)+r(v)\in[-1,1)\cup[t,\infty).$$
This is Puleo's convention (`IsMinusOneOneTRep` in `PuleoMultithreshold/ClassesCt.lean`). Membership in $C_t$ is invariant under graph
isomorphism. For a fixed $t>1$ we use the four **open bands**
$$L=(-\infty,-1),\qquad R=(-1,1),\qquad M=(1,t),\qquad Y=(t,\infty).$$
A representation is **strict** if no pair sum lies in $\{-1,1,t\}$. Then edges have sums in $R\cup Y$ and
non-edges have sums in $L\cup M$. We write "the pair $uv$ is $L$" for $s(u,v)\in L$, and so on.

---

## 1. Three basic tools

### Lemma 1 (strictification)
For $t>1$, $G\in C_t$ iff $G$ has a strict representation.

*Proof.* A strict representation satisfies Puleo's condition, because $R\subset[-1,1)$, $Y\subset[t,\infty)$, and $L\cup M$ misses
$[-1,1)\cup[t,\infty)$. Conversely, let $r$ represent $G$ and let $\Sigma$ be the finite set of pair sums. Let
$\delta=\min\{\theta-s:\theta\in\{-1,1,t\},\ s\in\Sigma,\ s<\theta\}$ (put $\delta=1$ if the set is empty), so $\delta>0$.
Put $r'=r+\delta/4$. Then every pair sum becomes $s'=s+\delta/2$, and $s<s'<s+\delta$.
If $s\in[-1,1)$ then $-1<s'<1$, because $1-s\ge\delta$. If $s\ge t$ then $s'>t$. If $s<-1$ then $s'<s+\delta\le-1$.
If $s\in[1,t)$ then $1<s'<t$. So $r'$ is strict and represents $G$. $\square$

### Lemma 2 (complement involution)
Let $\tau(t)=\dfrac{t+3}{t-1}$ for $t>1$. Then $\tau(t)>1$, $\tau(\tau(t))=t$, $\tau$ is strictly decreasing and
$\tau(3)=3$. For every graph $G$ and every $t>1$:
$$G\in C_t\iff \overline G\in C_{\tau(t)}.$$

*Proof.* The facts about $\tau$ follow from $\tau(t)=1+\frac4{t-1}$. Take a strict representation $r$ of $G$ at $t$ (Lemma 1) and put
$r'(v)=-\frac{2}{t-1}r(v)+\frac{t+1}{2(t-1)}$. Pair sums transform by the decreasing affine map
$\varphi(s)=\frac{t+1-2s}{t-1}$, which satisfies $\varphi(-1)=\tau(t)$, $\varphi(1)=1$ and $\varphi(t)=-1$. Hence $\varphi$ maps
$L\to(\tau(t),\infty)$, $R\to(1,\tau(t))$, $M\to(-1,1)$ and $Y\to(-\infty,-1)$. So edges of $G$ go to the non-edge bands at $\tau(t)$
and non-edges go to the edge bands. Thus $r'$ is a strict representation of $\overline G$ at $\tau(t)$. The converse follows by applying this to $\overline G$
and $\tau(t)$, since $\tau$ is an involution. $\square$

### Band calculus (used in §2–§3)
Fix $t>1$ and a strict representation $r$. The following facts are immediate from the band definitions.

* **(F1)** Edge $\Rightarrow s>-1$. Non-edge $\Rightarrow s<t$.
* **(F2)** An edge with $s>1$ is $Y$. An edge with $s<t$ is $R$.
* **(F3)** A non-edge with $s>-1$ is $M$. A non-edge with $s<1$ is $L$.
* **(F4)** *(edge below non-edge)* Suppose $x$ is an edge, $y$ is a non-edge and $s_x<s_y$. Then $x$ is $R$ and $y$ is $M$,
  because $s_y>s_x>-1$ gives $y\in M$, so $s_x<s_y<t$ gives $x\in R$.

**Cross arrays.** Let $P_1,\dots,P_m$ and $Q_1,\dots,Q_n$ be distinct vertices and put
$p_i=r(P_i)$, $q_j=r(Q_j)$ and $S_{ij}=p_i+q_j=s(P_i,Q_j)$. Then:

* **(F5)** *(translation)* $S_{ij}-S_{i'j}=p_i-p_{i'}$ does not depend on $j$, and $S_{ij}-S_{ij'}=q_j-q_{j'}$ does not depend
  on $i$. In particular $S_{ij}+S_{i'j'}=S_{ij'}+S_{i'j}$.
* **(F6)** *(crossing rule)* Suppose $(i,j)$ and $(i',j')$ are edges while $(i,j')$ and $(i',j)$ are non-edges
  ($i\ne i'$, $j\ne j'$). Then exactly one of the following holds:
  **(a)** both edges are $R$, and one of the two non-edges is $L$ while the other is $M$;
  **(b)** one edge is $R$, the other is $Y$, and both non-edges are $M$.

  *Proof.* Let $\Sigma=S_{ij}+S_{i'j'}=S_{ij'}+S_{i'j}$. If both edges are $Y$, then $\Sigma>2t$, but each non-edge is
  $<t$, a contradiction. If both edges are $R$, then $\Sigma\in(-2,2)$, which rules out both non-edges $L$ ($\Sigma<-2$) and both non-edges $M$
  ($\Sigma>2$). If one edge is $R$ and one is $Y$, then $\Sigma>t-1$. If a non-edge were $L$, then $\Sigma<-1+t$. So both are $M$. $\square$

  Useful forms: if a $Y$-edge or two $M$-non-edges occur, we are in (b). If an $L$-non-edge or two $R$-edges occur, we are in (a).

---

## 2. The graph $3K_2$: $\ 3K_2\in C_t\iff t>3$

### Lemma 3
$3K_2\in C_t$ for $t>3$, and $3K_2\notin C_t$ for $1<t\le 3$. Consequently, by Lemma 2 and $\tau(3)=3$,
$\overline{3K_2}\in C_t\iff 1<t<3$.

*Proof.* **($t>3$, this is Puleo's Lemma 1 with $p=3$.)** Write $t=3(1+2\varepsilon)$ with $\varepsilon>0$ and give
$x_1,y_1,x_2,y_2,x_3,y_3$ the ranks $0,0,-(1+\varepsilon),1+\varepsilon,-2(1+\varepsilon),2(1+\varepsilon)$.
The edges $x_iy_i$ have sum $0\in[-1,1)$. The twelve non-edges have sums
$-(1{+}\varepsilon)$ ($x_1x_2$, $y_1x_2$, $y_2x_3$), $-2(1{+}\varepsilon)$ ($x_1x_3$, $y_1x_3$), $-3(1{+}\varepsilon)$ ($x_2x_3$), all below $-1$,
and $1{+}\varepsilon$ ($x_1y_2$, $y_1y_2$, $x_2y_3$), $2(1{+}\varepsilon)$ ($x_1y_3$, $y_1y_3$), $3(1{+}\varepsilon)$ ($y_2y_3$), all in $[1,t)$.

**($t\le3$.)** Take a strict representation (Lemma 1). Label the edges $e_i=x_iy_i$ with $r(x_i)\le r(y_i)$.

1. *At most one edge is $Y$.* If $e_i$ and $e_j$ are both $Y$, then $s(x_i,x_j)+s(y_i,y_j)=s(x_i,y_i)+s(x_j,y_j)>2t$, but the two
   non-edges on the left are each $<t$.
2. *Two $R$-edges $e_i,e_j$.* Since $r(y_i)\ge\frac12 s(x_i,y_i)>-\frac12$, and likewise for $y_j$, we get $s(y_i,y_j)>-1$, so $y_iy_j$ is $M$ (F3).
   Then $s(x_i,x_j)=s(x_i,y_i)+s(x_j,y_j)-s(y_i,y_j)<1+1-1=1$, so $x_ix_j$ is $L$. Also
   $s(x_i,y_j)+s(x_j,y_i)\in(-2,2)$, so exactly one of $x_iy_j$, $x_jy_i$ is $L$ and the other is $M$.
   Write $e_j\prec e_i$ if $x_iy_j$ is $L$ (so $x_jy_i$ is $M$). Then $e_j\prec e_i$ implies
   $r(x_i)<r(x_j)$, because $s(x_i,y_j)<-1<s(x_j,y_j)$. And $\prec$ is transitive: if $e_k\prec e_j\prec e_i$, then
   $s(x_i,y_k)=s(x_j,y_k)+r(x_i)-r(x_j)<-1$, so $e_k\prec e_i$.
3. By step 1 at least two edges are $R$. Pick $R$-edges $e\prec e'$, with $e=xy$, $e'=x'y'$ and third edge $e''=x''y''$,
   and pick $z\in e''$ with $x'z$ in $M$, as follows. If $e''$ is $Y$, then
   $s(x',x'')+s(y',y'')=s(x',y')+s(x'',y'')>t-1$. So neither non-edge on the left is $L$ (each is $<t$), and both are $M$. Take $z=x''$.
   If $e''$ is $R$, then all three edges are $R$ and $\prec$ is a linear order on them. Label them so that $e\prec e'\prec e''$; then $x'y''$ is
   $M$, so take $z=y''$.
4. *The 4-cycle.* The identity $s(x',z)+s(y',x)-s(x,x')-s(z,y')=0$ holds. Here $s(x',z)>1$ and $s(x,y')>1$ (both are $M$),
   $s(x,x')<-1$ ($L$), and $s(z,y')<t$ (a non-edge, F1). So $0>3-t$, that is, $t>3$. $\square$

---

## 3. The split graphs $H_{a,b}$

### Definition
Let $a>b\ge3$ be integers. Put $c=c_{a,b}=1+\frac{2b}{a}\in(1,3)$ and $I=\{-a-2,\dots,a+2b-2\}\subset\mathbb Z$.
The graph $H_{a,b}$ has vertices $\alpha_u$ ($u\in I$) and $\beta_v$ ($v\in I$), with:
* $A=\{\alpha_u\}$ independent, and $B=\{\beta_v\}$ a clique;
* $\alpha_u\beta_v\in E\iff \chi(u-v)$, where $\chi(\delta)$ holds iff $-a<\delta<0$ or $\delta>b$.

Cross adjacency depends only on $\delta=u-v$. In the intended representation, the band of a cross pair is
$L$ for $\delta\le-a$, $R$ for $-a<\delta<0$, $M$ for $0\le\delta\le b$ and $Y$ for $\delta>b$.

### Theorem 4 (membership just above $c$)
$H_{a,b}\in C_t$ for every $t\in\bigl(c,\,c+\frac4a\bigr)$.

*Proof.* Note $a\ge4$. For $0<\varepsilon<\frac2{a-2}$ (so $\mu:=1+\varepsilon<2$) define
$$r(\alpha_u)=\tfrac{2\mu u}{a}-14,\qquad r(\beta_v)=15+\varepsilon-\tfrac{2\mu v}{a}.$$
*Cross pairs:* $S(u,v):=r(\alpha_u)+r(\beta_v)=1+\varepsilon+\frac{2\mu}{a}\delta$ with $\delta=u-v\in\mathbb Z$.
* $\delta\le-a$: $S\le1+\varepsilon-2\mu=-1-\varepsilon<-1$. This is $L$, and the pair is a non-edge.
* $-a+1\le\delta\le-1$: $-1<-1-\varepsilon+\frac{2\mu}a\le S\le1+\varepsilon-\frac{2\mu}a<1$. This is $R$, and the pair is an edge. Both outer
  inequalities are equivalent to $\varepsilon<\frac{2\mu}{a}$, that is, $\varepsilon(a-2)<2$.
* $0\le\delta\le b$: $1<1+\varepsilon\le S\le \ell(\varepsilon):=c+\varepsilon\bigl(1+\frac{2b}a\bigr)$. The pair is a non-edge.
* $\delta\ge b+1$: $S\ge \upsilon(\varepsilon):=c+\frac2a+\varepsilon\bigl(1+\frac{2(b+1)}a\bigr)$. The pair is an edge.

*Pairs inside $A$ and inside $B$:* every index is at most $a+2b-2<3a$, so
$r(\alpha_u)+r(\alpha_{u'})\le\frac{4\mu(a+2b-2)}{a}-28<24-28<-1$, and these are non-edges ($L$). Also
$r(\beta_v)+r(\beta_{v'})\ge30-\frac{4\mu(a+2b-2)}{a}>6>t$, and these are edges ($Y$), using $t<c+\frac4a<4$.

So $r$ is a strict representation at $t$ whenever $\ell(\varepsilon)<t<\upsilon(\varepsilon)$. Given $t\in(c,c+\frac4a)$, put
$$\varepsilon_1=\max\Bigl\{0,\ \tfrac{t-c-2/a}{1+2(b+1)/a}\Bigr\},\qquad
\varepsilon_2=\min\Bigl\{\tfrac{t-c}{1+2b/a},\ \tfrac{2}{a-2}\Bigr\}.$$
Then $\varepsilon_1<\varepsilon_2$. Indeed $\frac{t-c-2/a}{1+2(b+1)/a}$ is less than $\frac{t-c}{1+2b/a}$ (its numerator is smaller and its denominator larger)
and less than $\frac{2/a}{1+2(b+1)/a}=\frac2{a+2b+2}<\frac2{a-2}$. Any $\varepsilon\in(\varepsilon_1,\varepsilon_2)$ gives
$\ell(\varepsilon)<t<\upsilon(\varepsilon)$. $\square$

### Two forcing lemmas
In both lemmas, $t>1$ is arbitrary and $p_i,q_j$ are arbitrary reals with $S_{ij}=p_i+q_j$. A pattern entry $1$ means
$S_{ij}\in R\cup Y$, an entry $0$ means $S_{ij}\in L\cup M$, and an entry $\cdot$ means no assumption.
Facts (F1)–(F6) apply verbatim to $S$.

#### Lemma 6 (M-forcing, pattern $P_M$)
$$P_M=\begin{pmatrix}0&1&1&0\\1&0&1&0\\1&\cdot&0&1\\1&1&0&0\end{pmatrix}\quad\Longrightarrow\quad S_{33}\in M .$$

*Proof.* Suppose instead that $S_{33}\in L$.
1. Edges $(3,1)$ and $(3,4)$ give $S_{31},S_{34}>-1>S_{33}$. By (F5), $q_1-q_3=S_{31}-S_{33}>0$ and $q_4-q_3=S_{34}-S_{33}>0$.
2. $S_{14}=S_{13}+(q_4-q_3)>S_{13}>-1$. So $(1,4)$ is $M$, hence $S_{13}<S_{14}<t$ and $(1,3)$ is $R$. Next,
   $S_{11}=S_{13}+(q_1-q_3)>-1$, so $(1,1)$ is $M$. In the same way, $S_{24}>S_{23}>-1$ makes $(2,4)$ $M$ and $(2,3)$ $R$.
3. Crossing rule (F6):
   (C-a) rows 1,2 and columns 1,2, where $(1,1)$ is $M$: either [$(2,2)$ is $L$ and $(1,2),(2,1)$ are $R$] or [$(2,2)$ is $M$ and
   $\{(1,2),(2,1)\}$ is $\{R,Y\}$].
   (C-b) rows 1,4 and columns 1,3, where $(1,3)$ is $R$ and $(1,1)$ is $M$: either [$(4,1)$ is $R$ and $(4,3)$ is $L$] or [$(4,1)$ is $Y$ and $(4,3)$ is $M$].
   (C-c) rows 2,4 and columns 2,3, where $(2,3)$ is $R$: either [$(4,2)$ is $R$ and $\{(2,2),(4,3)\}$ is $\{L,M\}$] or [$(4,2)$ is $Y$ and $(2,2),(4,3)$ are $M$].
4. *Case $(4,3)$ is $L$.* By (C-b), $(4,1)$ is $R$. By (C-c), $(4,2)$ is $R$ and $(2,2)$ is $M$. By (C-a), $\{(1,2),(2,1)\}$ is $\{R,Y\}$.
   If $(2,1)$ is $Y$ and $(1,2)$ is $R$: then $q_4-q_1=S_{24}-S_{21}<t-t=0$ and $q_4-q_2=S_{14}-S_{12}>1-1=0$, so
   $-1<S_{42}<S_{44}<S_{41}<1$.
   If $(1,2)$ is $Y$ and $(2,1)$ is $R$: then $q_4-q_1=S_{24}-S_{21}>0$ and $q_4-q_2=S_{14}-S_{12}<0$, so
   $-1<S_{41}<S_{44}<S_{42}<1$.
   Either way the non-edge $(4,4)$ has its sum in $R$, a contradiction.
   *Case $(4,3)$ is $M$.* By (C-b), $(4,1)$ is $Y$. Then $S_{44}=S_{43}+(q_4-q_3)>1$, so $(4,4)$ is $M$, and
   $q_4-q_1=S_{44}-S_{41}<0$. If $(2,2)$ is $L$, then by (C-a) $(2,1)$ is $R$ and $q_4-q_1=S_{24}-S_{21}>1-1=0$, a contradiction. Otherwise (C-c)
   gives that $(4,2)$ is $Y$ and $(2,2)$ is $M$, and (C-a) gives that $\{(1,2),(2,1)\}$ is $\{R,Y\}$. If $(2,1)$ is $R$ we get the same contradiction. If $(1,2)$ is $R$, then
   $q_4-q_2=S_{14}-S_{12}>0$, but $q_4-q_2=S_{44}-S_{42}<t-t=0$, a contradiction. $\square$

#### Lemma 7 (L-forcing, pattern $P_L$)
$$P_L=\begin{pmatrix}0&0&1&0&0\\1&0&1&1&0\\1&1&0&1&0\\1&1&1&0&0\end{pmatrix}\quad\Longrightarrow\quad S_{35}\in L .$$

*Proof.* Suppose instead that $S_{35}\in M$. Note $q_4\ne q_5$, because $(3,4)$ is an edge and $(3,5)$ a non-edge, and
$p_2\ne p_3$, because of column 2.

**Case I: $q_4>q_5$.** Then $S_{34}=S_{35}+(q_4-q_5)>1$, so $(3,4)$ is $Y$ (F2). The crossing rule on rows 3,4 and columns 4,3, which contains
a $Y$-edge, gives that $(4,3)$ is $R$ and $(3,3),(4,4)$ are $M$. The crossing rule on rows 1,3 and columns 3,4, which also contains
the $Y$-edge $(3,4)$, gives that $(1,3)$ is $R$ and $(1,4)$ is $M$. Hence $p_4-p_3=S_{44}-S_{34}<t-t=0$.
* *I-i: $p_2>p_3$.* By (F5), $S_{2j}=S_{3j}+(p_2-p_3)>S_{3j}$ for every $j$. So $S_{23}>S_{33}>1$ and $(2,3)$ is $Y$; also $S_{24}>S_{34}>t$, and
  $S_{25}>S_{35}>1$, so $(2,5)$ is $M$. Hence $q_3-q_5=S_{23}-S_{25}>0$. The crossing rule on rows 2,3 and columns 3,2 (which contains the
  $Y$-edge $(2,3)$) gives that $(3,2)$ is $R$. So $q_2<q_3$ and $q_5>q_2$ (since $S_{35}>1>S_{32}$). Thus $q_2<q_5<q_3$, and
  $-1<S_{42}<S_{45}<S_{43}<1$. So the non-edge $(4,5)$ is in $R$, a contradiction.
* *I-ii: $p_2<p_3$.* Then $S_{23}<S_{33}<t$, so $(2,3)$ is $R$. The crossing rule on rows 2,3 and columns 3,2, where $(2,3)$ is $R$ and $(3,3)$ is $M$,
  gives either [$(3,2)$ is $R$ and $(2,2)$ is $L$] or [$(3,2)$ is $Y$ and $(2,2)$ is $M$]. The crossing rule on rows 2,4 and columns 4,2, where $(4,4)$ is $M$,
  gives either [$(2,4),(4,2)$ are $R$ and $(2,2)$ is $L$] or [$\{(2,4),(4,2)\}$ is $\{R,Y\}$ and $(2,2)$ is $M$]. The band of $(2,2)$ selects the
  alternative in both rules at once: either [$(2,2)$ is $L$, and $(3,2),(2,4),(4,2)$ are $R$] or [$(2,2)$ is $M$, $(3,2)$ is $Y$, and $\{(2,4),(4,2)\}$ is $\{R,Y\}$].
  * *$(2,2)$ is $L$:* $S_{25}=S_{24}-(q_4-q_5)<1$, so $(2,5)$ is $L$. Then $q_3-q_5=S_{23}-S_{25}>0$ and
    $q_5-q_2=S_{35}-S_{32}>0$, so $-1<S_{42}<S_{45}<S_{43}<1$, a contradiction.
  * *$(2,2)$ is $M$ and $(3,2)$ is $Y$:* the crossing rule on rows 1,3 and columns 3,2 gives that $(1,2)$ is $M$.
    - If $(4,2)$ is $Y$ and $(2,4)$ is $R$: $S_{25}=S_{24}-(q_4-q_5)<1$, so $(2,5)$ is $L$. Then $q_3-q_5=S_{23}-S_{25}>0$, so $S_{45}<S_{43}<1$ and $(4,5)$ is $L$. Also
      $p_1-p_2=S_{14}-S_{24}>0$ and $p_4-p_1=S_{42}-S_{12}>0$. So $S_{11}>S_{21}>-1$, which makes $(1,1)$ $M$ and $(2,1)$ $R$,
      and $S_{41}>S_{11}>1$, which makes $(4,1)$ $Y$. Now
      $q_1-q_5=S_{41}-S_{45}>t+1$, while $q_1-q_5=(S_{21}-S_{23})+(S_{33}-S_{35})<2+(t-1)$, a contradiction.
    - If $(2,4)$ is $Y$ and $(4,2)$ is $R$: $q_5<q_2$ (since $S_{35}<t<S_{32}$), so $S_{45}<S_{42}<1$ and $(4,5)$ is $L$. Then
      $q_5<q_3$, so $S_{25}<S_{23}<1$ and $(2,5)$ is $L$. Next, $p_4<p_1$ (from $S_{42}<1<S_{12}$) and $p_1<p_2$
      (from $S_{14}<t<S_{24}$). F4 in column 1 makes $(4,1)$ $R$ and $(1,1)$ $M$, so $S_{21}>S_{11}>1$ and
      $(2,1)$ is $Y$. Now $q_1-q_5=S_{21}-S_{25}>t+1$, while $q_1-q_5=(S_{41}-S_{43})+(S_{33}-S_{35})<2+(t-1)$, a contradiction.

**Case II: $q_4<q_5$.** Then $S_{34}<S_{35}<t$, so $(3,4)$ is $R$. In row 2, $S_{24}<S_{25}$, so by F4 $(2,4)$ is $R$ and
$(2,5)$ is $M$.
* *II-L: $(3,3)$ is $L$.* The crossing rule on rows 3,4 and columns 4,3 is then in case (a), so $(4,3)$ is $R$ and $(4,4)$ is $M$. The crossing rule on rows 2,3 and
  columns 3,2 is also in case (a), so $(2,3),(3,2)$ are $R$ and $(2,2)$ is $M$. The crossing rule on rows 2,4 and columns 4,2 has two $M$-non-edges, so it is in case (b), and
  $(4,2)$ is $Y$. Since $S_{35}>1>S_{32}$ we get $q_5>q_2$, so $S_{45}>S_{42}>t$. But $(4,5)$ is a non-edge, a contradiction.
* *II-M: $(3,3)$ is $M$.* The crossing rule on rows 3,4 and columns 4,3 gives either [$(4,3)$ is $R$ and $(4,4)$ is $L$] or [$(4,3)$ is $Y$ and $(4,4)$ is $M$].
  - *$(4,3)$ is $R$ and $(4,4)$ is $L$:* the crossing rule on rows 2,4 and columns 4,2 is in case (a), so $(4,2)$ is $R$ and $(2,2)$ is $M$. Then the crossing rule on rows 2,3
    and columns 3,2 is in case (b), so $\{(2,3),(3,2)\}$ is $\{R,Y\}$. If $(3,2)$ is $R$: $q_3-q_5=S_{23}-S_{25}>0$ and
    $q_5-q_2=S_{35}-S_{32}>0$, so $-1<S_{42}<S_{45}<S_{43}<1$. If $(3,2)$ is $Y$: $q_5<q_2$ and
    $q_5-q_3=S_{25}-S_{23}>0$, so $-1<S_{43}<S_{45}<S_{42}<1$. Either way the non-edge $(4,5)$ is in $R$, a contradiction.
  - *$(4,3)$ is $Y$ and $(4,4)$ is $M$:* $S_{45}>S_{44}>1$, so $(4,5)$ is $M$ and $q_3-q_5=S_{43}-S_{45}>0$. Then
    $S_{23}>S_{25}>1$, so $(2,3)$ is $Y$. The crossing rule on rows 2,3 and columns 3,2 gives that $(3,2)$ is $R$ and $(2,2)$ is $M$. So $q_5>q_2$,
    and $S_{42}<S_{45}<t$ makes $(4,2)$ $R$. The crossing rule on rows 2,4 and columns 4,2 now has two $R$-edges, so it is in case (a). But case (a) needs one $L$-non-edge,
    while both non-edges $(2,2),(4,4)$ are $M$. This is a contradiction. $\square$

### Theorem 5 (non-membership at and below $c$)
$H_{a,b}\notin C_t$ for every $t\in(1,c]$.

*Proof.* Suppose $r$ represents $H_{a,b}$ at some $t\in(1,c]$. By Lemma 1 we may take $r$ strict. Write
$S(u,v)=r(\alpha_u)+r(\beta_v)$ and $W=\{0,1,\dots,a+b-1\}$.

**(i) M-pairs.** Fix $u\in W$ and take rows $\alpha_{u+\rho_i}$ and columns $\beta_{u+\kappa_j}$ with
$(\rho_i)=(b-a-2,\ b-a-1,\ 0,\ b-1)$ and $(\kappa_j)=(-a-2,\ b-a-1,\ 0,\ b-1)$. All of these indices lie in $I$.
The differences $\rho_i-\kappa_j$ are
$$\begin{pmatrix} b&-1&b-a-2&-a-1\\ b+1&0&b-a-1&-a\\ a+2&a-b+1&0&1-b\\ a+b+1&a&b-1&0\end{pmatrix},$$
so by $\chi$, and using $a>b\ge3$, the cross adjacencies form exactly the pattern $P_M$. Entry $(3,2)$ is not used;
it equals 1 when $a\ge 2b$ and 0 otherwise. Lemma 6 gives $S(u,u)\in M$, so $S(u,u)>1$.

**(ii) L-pairs.** Fix $x\in\{0,\dots,b-1\}$, rows $\alpha_{x+\rho_i}$ with $(\rho_i)=(-2,-1,0,a)$, and columns $\beta_{x+\kappa_j}$
with $(\kappa_j)=(-b-2,-b-1,0,a-2,a)$. These indices lie in $I$. The differences
$$\begin{pmatrix} b&b-1&-2&-a&-a-2\\ b+1&b&-1&1-a&-a-1\\ b+2&b+1&0&2-a&-a\\ a+b+2&a+b+1&a&2&0\end{pmatrix}$$
give exactly $P_L$ (this uses $a\ge3$ and $2\le b<a$). Lemma 7 gives $S(x,x+a)\in L$, so $S(x,x+a)<-1$.

**(iii) Telescoping.** Define $\phi:W\to W$ by $\phi(u)=u+b$ for $u<a$ and $\phi(u)=u-a$ for $u\ge a$. This is the map
$u\mapsto u+b \bmod (a+b)$, so it is a bijection of $W$, and $\sum_{u\in W}\bigl(r(\alpha_u)-r(\alpha_{\phi(u)})\bigr)=0$. For $u<a$, the
pair $\alpha_{u+b}\beta_u$ is a non-edge ($\chi(b)$ is false), so $S(u+b,u)<t$ (F1) and
$$r(\alpha_u)-r(\alpha_{u+b})=S(u,u)-S(u+b,u)>1-t.$$
For $u\ge a$, apply (ii) with $x=u-a\in\{0,\dots,b-1\}$:
$$r(\alpha_u)-r(\alpha_{u-a})=S(u,u)-S(u-a,u)>1-(-1)=2.$$
Summing over the $a$ values $u<a$ and the $b$ values $u\ge a$ gives $0>a(1-t)+2b$, that is, $t>1+\frac{2b}a=c$. This contradicts $t\le c$. $\square$

**Remark.** Only cross pairs are used in Theorem 5. Lemmas 6 and 7 hold for every $t>1$, so the bound $t\le c$
enters only through the last line.

---

## 4. Proof of the Main Theorem

Let $1<t<t'$.

**Step 1: $t'<3$.** Choose an integer $a$ with $a\ge\frac{2}{t'-t}$ and $a>\frac{6}{t'-1}$, and put
$b=\lceil a(t'-1)/2\rceil-1$. Then $\frac{2b}a<t'-1\le\frac{2(b+1)}a$, so $c=c_{a,b}$ satisfies
$c<t'\le c+\frac2a$. Moreover $b\ge3$, because $a(t'-1)/2>3$, and $b\le a-1$, because $t'<3$. We also have $c\ge t'-\frac2a\ge t$. By
Theorem 4, $H_{a,b}\in C_{t'}$, since $t'\in(c,c+\frac4a)$. By Theorem 5, $H_{a,b}\notin C_t$, since $1<t\le c$. So $C_t\ne C_{t'}$.

**Step 2: $3<t$.** Then $1<\tau(t')<\tau(t)<3$. Step 1 gives a graph $G\in C_{\tau(t)}\setminus C_{\tau(t')}$.
By Lemma 2, $\overline G\in C_t\setminus C_{t'}$.

**Step 3: the remaining cases.** If $t'=3$, then $\overline{3K_2}\in C_t\setminus C_3$ (Lemma 3). If $t\le3<t'$, then
$3K_2\in C_{t'}\setminus C_t$ (Lemma 3).

These cases are exhaustive: $t'<3$, $t'=3$, $t\le 3<t'$, or $t>3$. So $C_t\ne C_{t'}$ in every case.

**Consequences.** $\neg$OQ3 is exactly this statement. For OQ2, the map $t\mapsto C_t$ is injective on the
uncountable set $(1,\infty)$, so its image is uncountable. (In `PuleoMultithreshold/ClassesCt.lean`, $C_t$ is `classCt t`, a set of
`FinGraph`s. Transport each $H_{a,b}$ to `Fin n` along any bijection; membership is isomorphism-invariant.) $\blacksquare$


---

# Part II. Unboundedness of $\Theta(G)$ When $t(\overline{G}) = 2$ (Open Question 4)

**Background.** Following Puleo's preliminary results, R. E. Jamison asked how the threshold number $\Theta(G)$ relates to the Cozzens–Leibowitz threshold dimension $t(\overline{G})$ or $t(G)$ ([Pul20], Question 3 & Acknowledgments), leading to Open Questions 4 and 5. (As noted in [Pul20, Theorem 7] together with [CL84], general Open Question 5 is already negative at $t(G) = 3$ via $K_{p \times 3}$; Corollary II.2 settles the remaining sharp $t = 2$ threshold.)

**Theorem II.1.** *For $m \ge 1$, let $G_m$ be the bipartite graph with disjoint independent parts $A = \{a_{i,j} : i, j \in [m]\}$ and $B = \{b_{p,q} : p, q \in [m]\}$, with cross-edges $a_{i,j} b_{p,q} \in E(G_m) \iff (p \ge i \text{ and } q \ge j)$. Then $t(\overline{G_m}) = 2$ for every $m \ge 2$, and for every $m \ge 1$,*
$$\frac{m + 1}{2} \le \Theta(G_m) \le 2m.$$
*In terms of $n = |V(G_m)| = 2m^2$, $\Theta(G_m) \ge (\sqrt{n/2} + 1)/2$, so $\Theta(G)$ is unbounded on $\{G : t(\overline{G}) = 2\}$.*

**Corollary II.2.** *For every $m \ge 2$, $H_m := \overline{G_m}$ satisfies $t(H_m) = 2$ and $\Theta(H_m) \ge \Theta(G_m) - 1 \ge (m - 1)/2 \to \infty$, so $\Theta(H)$ is also unbounded on $\{H : t(H) = 2\}$ (the $t = 2$ level of Open Question 5).*

### II.1. Proof that $t(\overline{G_m}) = 2$ for $m \ge 2$

A graph $T_w$ with $uv \in E(T_w) \iff w_u + w_v \ge 0$ ($u \neq v$) is a classical $1$-threshold graph ($\theta_1 = 0$). Define two weight functions on $V(G_m)$:
* $T_1$: $w(a_{i,j}) = -i$ and $w(b_{p,q}) = p$. Then $B$ is a clique ($p + p' \ge 2$), $A$ is independent ($-i - i' \le -2$), and $a_{i,j} b_{p,q} \in E(T_1) \iff p \ge i$.
* $T_2$: $w(a_{i,j}) = m + 1 - j$ and $w(b_{p,q}) = q - m - 1$. Then $A$ is a clique, $B$ is independent, and $a_{i,j} b_{p,q} \in E(T_2) \iff q \ge j$.

Hence $G_m = T_1 \cap T_2$, so $\overline{G_m} = \overline{T_1} \cup \overline{T_2}$ is a union of two threshold graphs and $t(\overline{G_m}) \le 2$. For $m \ge 2$, the vertices $a_{1,2}, b_{1,2}, a_{2,1}, b_{2,1}$ induce $2K_2$ in $G_m$ (since $a_{1,2}b_{2,1}$ fails $1 \ge 2$ in the second coordinate and $a_{2,1}b_{1,2}$ fails $1 \ge 2$ in the first), so $G_m$ is neither threshold nor complete [CH77], giving $t(\overline{G_m}) = 2$.

### II.2. Monotone Flip Lemma

**Lemma II.3.** *Let ranks $r$ and thresholds $\theta_1 < \cdots < \theta_k$ represent a graph $G$. Let $B \subseteq V(G)$, $a \in V(G) \setminus B$, and list $B$ as $\tau_1, \dots, \tau_N$ with $r(\tau_1) \le \cdots \le r(\tau_N)$. Then*
$$\operatorname{flips}(a) := \#\{1 \le s < N : [a\tau_s \in E(G)] \neq [a\tau_{s+1} \in E(G)]\} \le k.$$

*Proof.* Put $c_s := \#\{i \in [k] : \theta_i \le r(a) + r(\tau_s)\}$. Since $r(\tau_s)$ is non-decreasing, $0 \le c_1 \le \cdots \le c_N \le k$. Because $a \notin B$, $a \neq \tau_s$, so $a\tau_s \in E(G) \iff c_s$ is odd. Whenever $[a\tau_s \in E(G)] \neq [a\tau_{s+1} \in E(G)]$, $c_s$ and $c_{s+1}$ have opposite parity, forcing $c_{s+1} - c_s \ge 1$. Telescoping gives $\operatorname{flips}(a) \le c_N - c_1 \le k$. $\square$

*(Compare the interval-run observation for $2k$-threshold graphs in Monti–Sinaimeri [MS25, Obs. 1].)*

### II.3. Lower Bound $\Theta(G_m) \ge (m + 1)/2$

Let $G_m$ ($m \ge 2$) be $k$-threshold with ranks $r$, and order $B$ as $\tau_1, \dots, \tau_{m^2}$ with $r(\tau_1) \le \cdots \le r(\tau_{m^2})$. Consider the $2(m - 1)$ half-plane vertices
$$A' = \{a_{y,1} : 2 \le y \le m\} \cup \{a_{1,y} : 2 \le y \le m\} \subseteq A,$$
whose neighbourhoods in $B$ are $N(a_{y,1}) = \{b_{p,q} : p \ge y\}$ and $N(a_{1,y}) = \{b_{p,q} : q \ge y\}$. For each $1 \le s < m^2$, write $\tau_s = b_{p,q}$ and $\tau_{s+1} = b_{p',q'}$. Since $\tau_s \neq \tau_{s+1}$:
* if $p \neq p'$, then $y := \max(p, p') \in \{2, \dots, m\}$ separates them, so $a_{y,1} \in A'$ flips at step $s$;
* if $p = p'$ and $q \neq q'$, then $y := \max(q, q') \in \{2, \dots, m\}$ separates them, so $a_{1,y} \in A'$ flips at step $s$.

Summing over $1 \le s \le m^2 - 1$ and applying Lemma II.3 to each $a \in A'$ gives
$$2(m - 1)k \ge \sum_{a \in A'} \operatorname{flips}(a) \ge m^2 - 1 = (m - 1)(m + 1),$$
whence $k \ge (m + 1)/2$. (For $m = 1$, $G_1 \cong K_2$ has $\Theta(G_1) = 1 = (1+1)/2$.) $\square$

### II.4. Constructive Upper Bound $\Theta(G_m) \le 2m$ and Complement Bound

Put $M = 2m$ and $C = 20m^2$, assign ranks $r(b_{p,q}) = Mp + q$ and $r(a_{i,j}) = C - Mi - j$, and take the $2m$ strictly increasing thresholds $\theta_{2d+1} = C + Md$ and $\theta_{2d+2} = C + Md + m$ ($0 \le d < m$).
* **Cross pairs:** $r(a_{i,j}) + r(b_{p,q}) = C + Md + e$ with $d = p - i \in [-(m-1), m-1]$ and $e = q - j \in [-(m-1), m-1]$. If $d < 0$, the sum is $\le C - m - 1 < \theta_1$ ($0$ thresholds). If $d \ge 0$, it exceeds all $2d$ thresholds with index $d' < d$, lies below $\theta_{2d+2}$, and is $\ge \theta_{2d+1}$ iff $e \ge 0$; thus the count is $2d + [e \ge 0]$, which is odd iff $d \ge 0 \land e \ge 0$.
* **Within $A$ and $B$:** Every distinct $A$–$A$ sum is $\ge 36m^2 - 2m > 22m^2 - m = \theta_{2m}$ (count $2m$, even), and every distinct $B$–$B$ sum is $\le 4m^2 + 2m < C = \theta_1$ (count $0$, even).

Thus $\Theta(G_m) \le 2m$. Finally, prepending a threshold $\theta_0 < \min(\theta_1, \min_{u \neq v}(r_u + r_v))$ to any representation of a graph $X$ flips every edge parity, giving $\Theta(\overline{X}) \le \Theta(X) + 1$; applied to $X = H_m = \overline{G_m}$, this gives Corollary II.2. $\square$

---

# Appendix A. Readout of the Lean 4 Construction for Part I (`PuleoMultithreshold/ClassesCt.lean`)

While Sections 1–4 above use the single split graph $H_{a,b}$, the machine-checked formalization in `PuleoMultithreshold/ClassesCt.lean` shares the exact same outer architecture (strict perturbation `isMinusOneOneTThreshold_iff_strict`, complement involution `isMinusOneOneTThreshold_compl_iff`, $3K_2$ cutoff `isMinusOneOneTThreshold_threeK2_iff`, master gluing `classCt_ne_of_lt_of_sep_below_three`, and reflection-walk telescoping `reflection_cycle_lt_param`) and instantiates dense separation on $(1,3)$ via a $9(k+Q)$-vertex open-band graph `gadgetGraph k Q` equipped with a translation-invariant $5\times 4$ bipartite band-forcing gadget (`bipartite5x4_force`). For completeness, we record its exact human readout here.

### A.1. Universal open-band lattice scaling (`openBandGraph_isMinusOneOneTThreshold_above`)
Given an integer $Q\ge 2$, an integer $m_0\ge 1$, cutoff $c=1+\frac{m_0}{Q}$, and integer coordinates $Z:V\to\mathbb Z$ defining skeleton ranks $Y(v)=\frac12+\frac{Z(v)}{Q}$, let `openBandGraph Y c` have edges $uv$ ($u\ne v$) iff $Y(u)+Y(v)\in(-1,1)\cup(c,\infty)$. Since $Q(Y(u)+Y(v))=Q+Z(u)+Z(v)\in\mathbb Z$:
* every edge in $(-1,1)$ satisfies $|Y(u)+Y(v)|\le\frac{Q-1}{Q}$;
* every edge in $(c,\infty)$ satisfies $Y(u)+Y(v)\ge c+\frac1Q$;
* every non-edge satisfies $Y(u)+Y(v)\le -1$ or $1\le Y(u)+Y(v)\le c$.

For any $t'\in\bigl(c,\frac{cQ+1}{Q-1}\bigr)$, the open interval $\bigl(\max(1,\frac{t'}{c+1/Q}),\,\min(\frac{Q}{Q-1},\frac{t'}{c})\bigr)$ is non-empty; taking $\mu$ to be its midpoint and setting $r(v)=\mu Y(v)$ yields a `(-1,1,t')`-representation of `openBandGraph Y c`.

### A.2. Reflection-walk graph `gadgetGraph k Q`
Fix integers $Q\ge 4$ and $1\le k\le Q-2$, set $m=k+Q$ and $c=1+\frac{2k}{Q}\in(1,3)$, and define walk coordinates (`zWalkNat`) for $0\le j<m$:
$$z_j = \begin{cases} -2Qj, & 0\le j<k \quad (\text{$D$-steps}),\\ -2Qk + 2k(j-k), & k\le j<k+Q \quad (\text{$U$-steps}).\end{cases}$$
Modulo $m$, $z_{(j+1)\bmod m}=z_j-2Q$ for $0\le j<k$, and $z_{(j+1)\bmod m}=z_j+2k$ for $k\le j<k+Q$ (wrapping cleanly at $j=k+Q-1$ since $-2Qk+2k(Q-1)+2k=0=z_0$). The vertex set `GadgetVert m` has $9m$ vertices: walk vertices $u_j$, left auxiliaries $\alpha_{j,0..3}$, and right vertices $\beta_{j,0..3}$ ($j\in\mathbb Z_m$), with `gadgetZ` coordinates
$$Z(u_j)=z_j,\qquad Z(\alpha_{j,0..3})=(z_j-2Q,\ z_j-2Q+1,\ z_j+2k-1,\ z_j+2Q-1),$$
$$Z(\beta_{j,0..3})=(-z_j,\ -z_j-1,\ -z_j-2Q,\ -z_j-2Q+1).$$
Setting `gadgetGraph k Q := openBandGraph Y c` with $Y(v)=\frac12+\frac{Z(v)}{Q}$ makes distinct vertices $x,y$ adjacent iff $Z(x)+Z(y)\in(-2Q,0)\cup(2k,\infty)$ (`gadgetGraph_adj_iff`).

### A.3. The $5\times 4$ bipartite forcing lemma (`bipartite5x4_force`)
At each step $j<m$, put $a_0=u_j$, $a_1=u_{(j+1)\bmod m}$ if $j<k$ else $\alpha_{j,0}$ (so $Z(a_1)=z_j-2Q$ in both cases), $(a_2,a_3,a_4)=(\alpha_{j,1},\alpha_{j,2},\alpha_{j,3})$, and $(b_0,b_1,b_2,b_3)=(\beta_{j,0},\beta_{j,1},\beta_{j,2},\beta_{j,3})$ with $v_j:=b_0$. In $Z(a_p)+Z(b_q)$, $z_j$ cancels identically, giving
$$\begin{pmatrix}
0 & -1 & -2Q & -2Q+1 \\
-2Q & -2Q-1 & -4Q & -4Q+1 \\
-2Q+1 & -2Q & -4Q+1 & -4Q+2 \\
2k-1 & 2k-2 & 2k-2Q-1 & 2k-2Q \\
2Q-1 & 2Q-2 & -1 & 0
\end{pmatrix}\quad\stackrel{\text{adj}}{\longmapsto}\quad P_{5\times 4}=\begin{pmatrix}
0 & 1 & 0 & 1 \\
0 & 0 & 0 & 0 \\
1 & 0 & 0 & 0 \\
0 & 0 & 1 & 1 \\
1 & 1 & 1 & 0
\end{pmatrix}$$
for every $Q\ge 4$ and $1\le k\le Q-2$ (using $2\le 2k\le 2Q-4$).

**Proposition (`bipartite5x4_force`).** *For any $1<s<3$ and reals $a_0,\dots,a_4,b_0,\dots,b_3$ whose sums $S_{pq}=a_p+b_q$ strictly realize $P_{5\times 4}$ at threshold $s$, we have $S_{00}>1$ and $S_{10}<-1$.*

*Proof (`bipartite5x4_ordered`).* Since swapping $a_0\leftrightarrow a_3$ and $b_1\leftrightarrow b_2$ preserves $P_{5\times 4}$, assume $b_1\le b_2$ and prove $S_{00}>1$, $S_{30}>1$, and $S_{10}<-1$ together (entry $(4,0)$ is not needed once $b_1\le b_2$):
1. **$b_1\le b_2\le b_3$ (impossible for all $s>1$):** F4 on $(0,1),(0,2)$ gives $(0,1)\in R$ and $(0,2)\in M$; then $S_{03}\ge S_{02}>1$ gives $(0,3)\in Y$ ($S_{03}>s$). Since $S_{23},S_{43}<s$, we get $a_2<a_0$ and $a_4<a_0$. F4 on $(2,0),(0,0)$ gives $(2,0)\in R, (0,0)\in M$, and $S_{42}<S_{02}<s$ gives $(4,2)\in R$. From $S_{01}<1<S_{00}$ we get $b_1<b_0$, so $S_{21}<S_{20}<1\Rightarrow(2,1)\in L$; with $S_{41}>-1$ this gives $a_2<a_4$, so $S_{22}<S_{42}<1\Rightarrow(2,2)\in L$. Also $S_{23}=S_{20}+S_{03}-S_{00}>-1+s-s=-1\Rightarrow(2,3)\in M$, whence $b_3-b_2=S_{23}-S_{22}>2$. Meanwhile $b_2-b_0=S_{22}-S_{20}<0$, so $S_{32}<S_{30}<s\Rightarrow(3,2)\in R$, giving $S_{31}\le S_{32}<1\Rightarrow(3,1)\in L$. Then $S_{33}=S_{31}+S_{43}-S_{41}<-1+s-(-1)=s\Rightarrow(3,3)\in R$, so $b_3-b_2=S_{33}-S_{32}<2$, a contradiction.
2. **$b_1\le b_3\le b_2$:** F4 on $(0,3),(0,2)$ gives $(0,3)\in R, (0,2)\in M$, and F4 on $(4,1),(4,3)$ gives $(4,1)\in R, (4,3)\in M$, so $S_{42}\ge S_{43}>1\Rightarrow(4,2)\in Y$. Comparing $(4,2)\in Y$ with $(1,2),(2,2)$ gives $a_1<a_4$ and $a_2<a_4$, so $S_{11},S_{21}<S_{41}<1\Rightarrow(1,1),(2,1)\in L$. Next, $S_{13}=S_{11}+S_{03}-S_{01}<-1+1-(-1)=1\Rightarrow(1,3)\in L$. Since $S_{00}=S_{20}+S_{01}-S_{21}>-1\Rightarrow(0,0)\in M$, we get $b_0-b_3=S_{00}-S_{03}>0$, so $S_{30}>S_{33}>-1\Rightarrow(3,0)\in M$ and $S_{33}<S_{30}<s\Rightarrow(3,3)\in R$, hence $S_{31}\le S_{33}<1\Rightarrow(3,1)\in L$. Then $S_{32}=S_{31}+S_{02}-S_{01}<s\Rightarrow(3,2)\in R$, giving $b_2-b_3=S_{32}-S_{33}<2$ and $S_{12}=S_{13}+(b_2-b_3)<1\Rightarrow(1,2)\in L$. Finally, using $s<3$, $S_{10}=S_{12}+S_{00}-S_{02}<-1+s-1=s-2<1\Rightarrow(1,0)\in L$.
3. **$b_3\le b_1\le b_2$:** F4 on $(0,1),(0,2)$ gives $(0,1)\in R, (0,2)\in M$. From $b_3\le b_1$ on row 3, $(3,3)\in R$ and $(3,1)\in M$, so $S_{32}\ge S_{31}>1\Rightarrow(3,2)\in Y$. Comparing $(3,2)\in Y$ with $(1,2),(2,2)$ gives $a_1<a_3$ and $a_2<a_3$, so $S_{13},S_{23}<S_{33}<1\Rightarrow(1,3),(2,3)\in L$; also $S_{11}=S_{13}+S_{01}-S_{03}<1\Rightarrow(1,1)\in L$. From $b_0-b_3=S_{20}-S_{23}>0$, both $S_{00}>S_{03}>-1\Rightarrow(0,0)\in M$ and $S_{30}>S_{33}>-1\Rightarrow(3,0)\in M$. Finally, using $s<3$, $S_{10}=S_{11}+S_{30}-S_{31}<-1+s-1=s-2<1\Rightarrow(1,0)\in L$. $\square$

### A.4. Lower bound and Archimedean choice (`gadgetGraph_lt_param`, `sep_below_three`)
In any strict representation of `gadgetGraph k Q` at $s\in(1,3)$, Proposition A.3 gives $r(u_j)+r(v_j)>1$ for all $j<m$ and $r(v_j)+r(u_{(j+1)\bmod m})<-1$ on all $k$ $D$-steps; on all $Q$ $U$-steps, $Z(v_j)+Z(u_{(j+1)\bmod m})=2k$ is a non-edge, so `reflection_cycle_lt_param` yields $s>1+\frac{2k}{Q}=c$. Given $1<t<t'<3$, choosing $Q>6/\min(t'-t,t-1,3-t')$ (`Q ≥ 4`) and $k=\lceil(t'-1)Q/2\rceil-1$ satisfies $1\le k\le Q-2$ and $t<c<t'<\frac{cQ+1}{Q-1}$, so `gadgetGraph k Q` lies in $C_{t'}\setminus C_t$.

*(Note: In `PuleoMultithreshold/BoundednessOQ4.lean`, the unboundedness of $\Theta$ on $G_m = T_1 \cap T_2$ is proved via an equivalent quadratic-sum path inequality `not_isKThreshold_grid` over all $m^2$ quadrant vertices, establishing $\neg \text{OpenQuestion4}$ directly in Lean 4.)*

---

## Formal Verification and Methodology

* **Lean 4 formalizations:** `PuleoMultithreshold/ClassesCt.lean` (`puleo_open_question_3_false`, `puleo_open_question_2_true`) and `PuleoMultithreshold/BoundednessOQ4.lean` (`puleo_open_question_4_false`) compile under `leanprover/lean4:v4.33.1` with Mathlib `v4.33.1`, zero `sorry` declarations, and standard foundational axioms only (`propext`, `Classical.choice`, `Quot.sound`).
* **Methodology disclosure:** The constructions, proofs, exact LP/SMT cross-checks, and Lean 4 formalizations were developed using an AI-assisted mathematical discovery workflow (Claude Opus and Gemini) orchestrated and verified by the author.

## References

* **[CH77]** V. Chvátal and P. L. Hammer, *Aggregation of inequalities in integer programming*, Ann. Discrete Math. **1** (1977), 145–162.
* **[CL84]** M. B. Cozzens and R. Leibowitz, *Threshold dimension of graphs*, SIAM J. Algebraic Discrete Methods **5**(4) (1984), 579–595.
* **[JS20]** R. E. Jamison and A. P. Sprague, *Multithreshold graphs*, J. Graph Theory **94**(4) (2020), 518–530.
* **[MS25]** A. Monti and B. Sinaimeri, *On $k$-threshold graphs and related classes*, Acta Inform. **62** (2025).
* **[Pul20]** G. J. Puleo, *Some results on multithreshold graphs*, Graphs Combin. **36**(3) (2020), 913–919; `arXiv:1905.00099v1`.
