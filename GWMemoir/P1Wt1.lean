import GWMemoir.P1NN66

/-!
# Comparison of sc-structures level by level

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 and Theorem 1.7 (p. 5:
any strictly increasing sequence `0 < δ₀ < δ₁ < … < 2π` of weights); 2021 book, Definition 1.1.15
and Proposition 1.2.1 (sc^k maps and their level operators).

Sc-smoothness of a map is a statement on every level `m` and the levels above it.  The levels of
`H^{3+m,δ_m}` above `m` may be replaced by larger spaces `H^{3+n,δ'_n}` with `δ'_m = δ_m` and
`δ'_n ≤ δ_n` for `n > m`: a map which is sc^k for all these auxiliary structures is sc^k.

* `P1wtCmp f k m`: the data of such a comparison at level `m`: an sc^k map `f' : U' → F'`,
  compatible continuous linear maps `E_n → E'_n` for `n ≥ m`, and a continuous linear map
  `F'_m → F_m` which takes the values of `f'` to those of `f`;
* **`p1wt_isSck_of_cmp`**: if there is a comparison at every level `m`, then `f` is sc^k.
-/

set_option maxSynthPendingDepth 3

open Set Filter Topology Polyfold

noncomputable section

namespace GWMemoir

/-- **A comparison at level `m`** of a map `f : U → F` with an sc^k map `f' : U' → F'`: compatible
continuous linear maps `i_n : E_n → E'_n`, `n ≥ m`, taking `U_n` into `U'_n`, and
`q : F'_m → F_m` with `q (f' (i_m x)) = f x` on `U_m`. -/
structure P1wtCmp {E F : ScBanach} (U : Set (E 0)) (f : E 0 → F 0) (k m : ℕ) where
  E' : ScBanach
  F' : ScBanach
  U' : Set (E' 0)
  f' : E' 0 → F' 0
  hU' : IsScDomain E' U'
  hf' : IsSck k E' F' U' f'
  i : ∀ n, m ≤ n → E n →L[ℝ] E' n
  incl : ∀ n (h : m ≤ n) (x : E (n + 1)),
    i n h (E.incl n x) = E'.incl n (i (n + 1) (h.trans n.le_succ) x)
  maps : ∀ n (h : m ≤ n), MapsTo (i n h) (E.lvlSet U n) (E'.lvlSet U' n)
  q : F' m →L[ℝ] F m
  eq : ∀ x ∈ E.lvlSet U m, F.toBase m (q (levelMap f' m (i m le_rfl x))) = f (E.toBase m x)

/-- A comparison for sc^{k+1} is one for sc^k. -/
def P1wtCmp.of_succ {E F : ScBanach} {U : Set (E 0)} {f : E 0 → F 0} {k m : ℕ}
    (C : P1wtCmp U f (k + 1) m) : P1wtCmp U f k m :=
  { C with hf' := C.hf'.of_succ }

/-- The level map of `f` through a comparison. -/
lemma P1wtCmp.levelMap_eq {E F : ScBanach} {U : Set (E 0)} {f : E 0 → F 0} {k m : ℕ}
    (C : P1wtCmp U f k m) {x : E m} (hx : x ∈ E.lvlSet U m) :
    levelMap f m x = C.q (levelMap C.f' m (C.i m le_rfl x)) :=
  levelMap_eq_of_toBase_eq (C.eq x hx)

/-- With comparisons at all levels the map is sc⁰. -/
lemma p1wt_isSc0_of_cmp {E F : ScBanach} {U : Set (E 0)} {f : E 0 → F 0} {k : ℕ}
    (C : ∀ m, P1wtCmp U f k m) : IsSc0 E F U f :=
  ⟨fun m x hx => ⟨_, (C m).eq x hx⟩, fun m => by
    refine ContinuousOn.congr ?_ fun x hx => (C m).levelMap_eq hx
    exact (C m).q.continuous.comp_continuousOn (((C m).hf'.isSc0.continuousOn m).comp
      ((C m).i m le_rfl).continuous.continuousOn ((C m).maps m le_rfl))⟩

section Step

variable {E F : ScBanach} {U : Set (E 0)} {f : E 0 → F 0} {k : ℕ}

/-- The level operators of `f` through the comparisons. -/
def p1wtDl (C : ∀ m, P1wtCmp U f (k + 1) m) (m : ℕ) (x : E (m + 1)) : E m →L[ℝ] F m :=
  (C m).q.comp ((levelDeriv (scDeriv (C m).U' (C m).f') m ((C m).i (m + 1) m.le_succ x)).comp
    ((C m).i m le_rfl))

/-- **The level conditions of sc¹** for the operators `p1wtDl`. -/
lemma p1wt_isSc1Levels (C : ∀ m, P1wtCmp U f (k + 1) m) : IsSc1Levels U f (p1wtDl C) where
  hasFDerivWithinAt m x hx := by
    have hD := (C m).hf'.1.isSc1With_scDeriv
    have h1 := hD.hasFDerivWithinAt_level (C m).hU' (m := m)
      ((C m).maps (m + 1) m.le_succ hx)
    have h2 := (C m).q.hasFDerivAt.comp_hasFDerivWithinAt x
      (h1.comp x ((C m).i (m + 1) m.le_succ).hasFDerivWithinAt ((C m).maps (m + 1) m.le_succ))
    have e : ∀ y ∈ E.lvlSet U (m + 1), (levelMap f m ∘ E.incl m) y =
        ((C m).q ∘ (levelMap (C m).f' m ∘ (C m).E'.incl m) ∘ (C m).i (m + 1) m.le_succ) y := by
      intro y hy
      change levelMap f m (E.incl m y) = _
      rw [(C m).levelMap_eq (x := E.incl m y) hy, (C m).incl m le_rfl y]
      rfl
    refine (h2.congr e (e x hx)).congr_fderiv ?_
    ext v
    simp only [p1wtDl, ContinuousLinearMap.comp_apply]
    rw [(C m).incl m le_rfl v]
  continuousOn m := by
    have hD := (C m).hf'.1.isSc1With_scDeriv
    have h := hD.continuousOn_levelDeriv m
    refine (C m).q.continuous.comp_continuousOn (h.comp (f := fun p : E (m + 1) × E m =>
      ((C m).i (m + 1) m.le_succ p.1, (C m).i m le_rfl p.2)) ?_ ?_)
    · exact (((C m).i (m + 1) m.le_succ).continuous.comp continuous_fst).continuousOn.prodMk
        (((C m).i m le_rfl).continuous.comp continuous_snd).continuousOn
    · exact fun p hp => ⟨(C m).maps (m + 1) m.le_succ hp.1, mem_univ _⟩

/-- **The comparison of the derivatives** `(x, h) ↦ Df(x) h`. -/
def p1wtCmpD (hU : IsScDomain E U) (C : ∀ m, P1wtCmp U f (k + 1) m) (m : ℕ) :
    P1wtCmp (E := E.tangent) (F := F) (E.tangentSet U) (fun p => p1wtDl C 0 p.1 p.2) k m where
  E' := (C m).E'.tangent
  F' := (C m).F'
  U' := (C m).E'.tangentSet (C m).U'
  f' := fun p => scDeriv (C m).U' (C m).f' p.1 p.2
  hU' := (C m).hU'.tangentSet
  hf' := IsSck.comp (C m).hU'.tangentSet (isScDomain_univ _)
    ((ScBanach.prodSndOp (C m).F'.shift (C m).F').isScSmooth (isScDomain_univ _) k) (C m).hf'.2
    (mapsTo_univ _ _)
  i n h := ((C m).i (n + 1) (h.trans n.le_succ)).prodMap ((C m).i n h)
  incl n h x := Prod.ext ((C m).incl (n + 1) (h.trans n.le_succ) x.1) ((C m).incl n h x.2)
  maps n h x hx := by
    rw [ScBanach.mem_lvlSet_tangentSet] at hx ⊢
    exact (C m).maps (n + 1) (h.trans n.le_succ) hx
  q := (C m).q
  eq x hx := by
    rw [ScBanach.mem_lvlSet_tangentSet] at hx
    have hD := (C m).hf'.1.isSc1With_scDeriv
    have hx' := (C m).maps (m + 1) m.le_succ hx
    have e : levelMap (E := (C m).E'.tangent) (F := (C m).F')
        (fun p => scDeriv (C m).U' (C m).f' p.1 p.2) m
        ((((C m).i (m + 1) m.le_succ).prodMap ((C m).i m le_rfl)) x) =
        levelDeriv (scDeriv (C m).U' (C m).f') m ((C m).i (m + 1) m.le_succ x.1)
          ((C m).i m le_rfl x.2) := by
      apply levelMap_eq_of_toBase_eq
      rw [hD.toBase_levelDeriv hx', ScBanach.tangent_toBase]
      rfl
    rw [ScBanach.tangent_toBase]
    refine Eq.trans ?_ ((p1wt_isSc1Levels C).toBase_apply hU (p1wt_isSc0_of_cmp C) hx x.2)
    exact congrArg (fun y => F.toBase m ((C m).q y)) e

end Step

/-- **A map with comparisons at every level is sc^k.** -/
theorem p1wt_isSck_of_cmp : ∀ {k : ℕ} {E F : ScBanach} {U : Set (E 0)} {f : E 0 → F 0},
    IsScDomain E U → (∀ m, P1wtCmp U f k m) → IsSck k E F U f
  | 0, _, _, _, _, _, C => p1wt_isSc0_of_cmp C
  | k + 1, E, F, U, f, hU, C => by
    have h1 : IsSc1With U f (p1wtDl C 0) :=
      (p1wt_isSc1Levels C).isSc1With hU (p1wt_isSc0_of_cmp C)
    have hk : IsSck k E F U f := p1wt_isSck_of_cmp hU fun m => (C m).of_succ
    have hg := p1wt_isSck_of_cmp (k := k) hU.tangentSet (p1wtCmpD hU C)
    have hf1 : IsSck k E.tangent F.shift (E.tangentSet U)
        (levelMap f 1 ∘ (ScBanach.prodFstOp E.shift E) 0) :=
      IsSck.comp hU.tangentSet hU.shift (hk.shift hU)
        ((ScBanach.prodFstOp E.shift E).isScSmooth hU.tangentSet k) fun p hp => hp
    refine ⟨h1.isSc1, IsSck.congr hU.tangentSet ?_ (IsSck.scPair hU.tangentSet hf1 hg)⟩
    exact (IsSc1.tangentMap_eqOn h1 (hU.uniqueDiffWithinAt 1)).symm

end GWMemoir
