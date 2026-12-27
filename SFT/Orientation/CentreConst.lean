import SFT.Orientation.BuildingSplit
import SFT.Orientation.BuildingEnds
import SFT.Orientation.CylinderConstraint

/-!
# The sections with common constants at the interfaces, as variables of a chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4.

`X` is a chart centred at a building without nodes inside the floors. The operator of the floors with common constants at the interfaces is defined on the pairs `(k, w)`: `k ∈ U` are the constants, `w` is a section which vanishes at all punctures, and `(k, w)` stands for the section `ξ k + w`, where `ξ k` has the limits `c k` at the punctures. The pairs which satisfy the linear conditions of the chart are variables of the chart, with
the parameters `r = 0`, `v = 0` and the constants `c k`. These are the variables which both operators have in common.

* `exists_split_of_ker`: a subspace which is the kernel of a map to a finite-dimensional space has a complement on which this map is injective.
* `ConstLift`: the sections `σ k` for the constants `k`; **`exists_constLift`**: they exist for a linear family of sections with limits.
* `ConstLift.sect`, `ConstLift.sev_sect_condPts`: the section `σ k + w`; at the points with conditions its value is the one of `ξ k + w`.
* `ConstLift.con`, `ConstLift.surjective_con`: the conditions; `ConstLift.splitU`: the splitting of the pairs `(k, w)` by the conditions.
* `ConstLift.toK`: the pairs which satisfy the conditions as variables of the chart; `ConstLift.toK_params`; **`ConstLift.mem_range_toK`**: which variables of the chart these are; **`ConstLift.exists_splitK`**: they have a complement of finite dimension.

If there is no interface, then `U = 0`, and the pairs are the sections which vanish at the punctures.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation

/-! ## 1. A complement of finite dimension -/

section Abstract

variable {G E Z : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- **A subspace `j G` which is the kernel of `φ : E → Z`, `Z` of finite dimension**: `E ≅ G × φ(E)`, with the second component `φ`. -/
theorem exists_split_of_ker (j : G →L[ℝ] E) (hj : Injective j) (φ : E →L[ℝ] Z) (h : ∀ p, φ p = 0 ↔ p ∈ range j) :
    ∃ e : E ≃L[ℝ] G × LinearMap.range (φ : E →ₗ[ℝ] Z), (∀ x, e.symm (x, 0) = j x) ∧ ∀ p, ((e p).2 : Z) = φ p := by
  let φ' : E →ₗ[ℝ] LinearMap.range (φ : E →ₗ[ℝ] Z) := (φ : E →ₗ[ℝ] Z).rangeRestrict
  obtain ⟨R, hR⟩ := φ'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (φ : E →ₗ[ℝ] Z).surjective_rangeRestrict)
  have hR' : ∀ z, φ (R z) = z := fun z => congrArg Subtype.val (LinearMap.congr_fun hR z)
  have hj0 : ∀ x, φ (j x) = 0 := fun x => (h _).2 ⟨x, rfl⟩
  let g : G × LinearMap.range (φ : E →ₗ[ℝ] Z) →L[ℝ] E := j.coprod (LinearMap.toContinuousLinearMap R)
  have hg : ∀ v, g v = j v.1 + R v.2 := fun _ => rfl
  have hφ : ∀ v, φ (g v) = v.2 := fun v => by rw [hg, map_add, hj0, hR', zero_add]
  have b1 : Injective g := (injective_iff_map_eq_zero g).2 fun v hv => by
    have h2 : v.2 = 0 := Subtype.ext ((hφ v).symm.trans (by rw [hv, map_zero]; rfl))
    rw [hg, h2, map_zero, add_zero] at hv
    exact Prod.ext (hj (hv.trans (map_zero j).symm)) h2
  have b2 : Surjective g := fun p => by
    obtain ⟨x, hx⟩ := (h (p - R (φ' p))).1 (by rw [map_sub, hR']; exact sub_self _)
    exact ⟨(x, φ' p), by rw [hg, hx, sub_add_cancel]⟩
  let e := ContinuousLinearEquiv.ofBijective g (LinearMap.ker_eq_bot.2 b1) (LinearMap.range_eq_top.2 b2)
  have he : ∀ v, e v = g v := fun _ => rfl
  refine ⟨e.symm, fun x => ?_, fun p => ?_⟩
  · change e (x, 0) = j x
    rw [he, hg, map_zero, add_zero]
  · rw [← hφ, ← he, e.apply_symm_apply]

/-- The same with `ℝ^d` as the complement. -/
theorem exists_split_fin (j : G →L[ℝ] E) (hj : Injective j) (φ : E →L[ℝ] Z) (h : ∀ p, φ p = 0 ↔ p ∈ range j) : ∃ (d : ℕ) (e : E ≃L[ℝ] G × (Fin d → ℝ)), ∀ x, e.symm (x, 0) = j x := by
  obtain ⟨e, he, -⟩ := exists_split_of_ker j hj φ h
  let i := (Module.finBasis ℝ (LinearMap.range (φ : E →ₗ[ℝ] Z))).equivFun.toContinuousLinearEquiv
  refine ⟨_, e.trans ((ContinuousLinearEquiv.refl ℝ G).prodCongr i), fun x => ?_⟩
  change e.symm (x, i.symm 0) = _
  rw [map_zero]; exact he x

/-- **The splitting by conditions which are onto**: `E ≅ ker φ × Z`. -/
theorem exists_split_of_surjective (φ : E →L[ℝ] Z) (h : Surjective φ) :
    ∃ e : E ≃L[ℝ] LinearMap.ker (φ : E →ₗ[ℝ] Z) × Z, (∀ x, e.symm (x, 0) = x) ∧ ∀ p, (e p).2 = φ p := by
  haveI : CompleteSpace (LinearMap.ker (φ : E →ₗ[ℝ] Z)) := φ.isClosed_ker.completeSpace_coe
  obtain ⟨e, e1, e2⟩ := exists_split_of_ker (LinearMap.ker (φ : E →ₗ[ℝ] Z)).subtypeL Subtype.val_injective φ fun p => ⟨fun hp => ⟨⟨p, hp⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.2⟩
  let i : LinearMap.range (φ : E →ₗ[ℝ] Z) ≃L[ℝ] Z := (LinearEquiv.ofTop _ (LinearMap.range_eq_top.2 h)).toContinuousLinearEquiv
  refine ⟨e.trans ((ContinuousLinearEquiv.refl ℝ _).prodCongr i), fun x => ?_, fun p => e2 p⟩
  change e.symm (x, i.symm 0) = _
  rw [map_zero]; exact e1 x

end Abstract

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} [Fintype (endSystem δ X.hB).Γ] {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u}
  {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]

/-! ## 2. The sections for the constants -/

/-- **The sections for the constants `k ∈ U`**: `ξ k` has the limits `c k`, and `(c k, σ k)` stands for `ξ k` in the variables of the chart. -/
structure ConstLift (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) (D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u) (ξ : U →ₗ[ℝ] X.Srf.S → ℝ × (Fin X.N → ℝ)) (c : U →ₗ[ℝ] ((endSystem δ X.hB).Γ → ℝ × ℝ)) where
  /-- the sections -/
  σ : U →L[ℝ] (SecX X 𝒜 h) 0
  reps : ∀ k, Reps 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) (c k, σ k) (ξ k)

variable {ξ : U →ₗ[ℝ] X.Srf.S → ℝ × (Fin X.N → ℝ)} {c : U →ₗ[ℝ] ((endSystem δ X.hB).Γ → ℝ × ℝ)}

/-- **They exist** for every linear family of smooth sections with limits. -/
theorem exists_constLift (hc : ∀ k, HasLimits 𝒜 D₀ (c k) (ξ k)) : Nonempty (ConstLift 𝒜 h D₀ ξ c) := by
  obtain ⟨s, s1, s2⟩ := exists_lift_map 𝒜 h D₀ (le_refl 2) 0 ξ c hc
  exact ⟨⟨.snd ℝ _ _ ∘L s, fun k => by
    have e : (c k, (s k).2) = s k := Prod.ext (s1 k).symm rfl
    change Reps 0 _ _ _ (c k, (s k).2) _
    rw [e]; exact s2 k⟩⟩

namespace ConstLift

variable (S : ConstLift 𝒜 h D₀ ξ c)

/-- **The section `σ k + w`**. -/
def sect : (U × secF 𝒜 h 0) →L[ℝ] (SecX X 𝒜 h) 0 := S.σ ∘L .fst ℝ _ _ + sndF 𝒜 h 0 ∘L incF 𝒜 h 0 ∘L .snd ℝ _ _

theorem sect_apply (x : U × secF 𝒜 h 0) : S.sect x = S.σ x.1 + SecSp.sect (incF 𝒜 h 0 x.2) := rfl

theorem sev_sect (x : U × secF 𝒜 h 0) (y : X.Srf.S) : sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 y (S.sect x) = sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 y (S.σ x.1) + sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) 0 y x.2 := by
  rw [sect_apply, map_add]
  exact congrArg (_ + ·) (val_incF x.2 y)

/-- **`(c k, σ k + w)` stands for `ξ k + w`**. -/
theorem reps_sect (x : U × secF 𝒜 h 0) : Reps 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) (c x.1, S.sect x) fun y => sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) 0 y x.2 + ξ x.1 y := fun y hy => by
  have h1 := S.reps x.1 y hy
  rw [fullEv_apply] at h1 ⊢
  change _ = sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) 0 y x.2 + ξ x.1 y
  rw [← h1]
  change sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 y (S.sect x) + (D₀.fields 𝒜 h).X (c x.1) y = _ + (sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 y (S.σ x.1) + (D₀.fields 𝒜 h).X (c x.1) y)
  rw [S.sev_sect]
  abel

/-- **The values at the points with conditions** are those of `ξ k + w`. -/
theorem sev_sect_condPts (hD : CutVanishes D₀ X.condPts) (x : U × secF 𝒜 h 0) {y : X.Srf.S} (hy : y ∈ X.condPts) :
    sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 y (S.sect x) = sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) 0 y x.2 + ξ x.1 y :=
  (fullEv_condPts hD (c x.1, S.sect x) hy).symm.trans (S.reps_sect x y (X.condPts_notMem hy))

/-! ## 3. The conditions -/

/-- **The linear conditions of the chart** on the pairs `(k, w)`. -/
def con : (U × secF 𝒜 h 0) →L[ℝ] (Fin (X.B.top + 1) → ℝ) × ((z : X.K.pts) → RN (X.K.type z).d × (Fin (levN X z) → ℝ)) := conV X 𝒜 h ∘L S.sect

theorem con_apply (x : U × secF 𝒜 h 0) : S.con x = conV X 𝒜 h (S.sect x) := rfl

/-- **The levels**: the averages of `ξ k + w` over the anchors. -/
theorem con_fst (hD : CutVanishes D₀ X.condPts) (x : U × secF 𝒜 h 0) (i : Fin (X.B.top + 1)) :
    (S.con x).1 i = ((X.A.Υ i).card : ℝ)⁻¹ * ∑ y ∈ X.A.Υ i, (sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) 0 y x.2 + ξ x.1 y).1 := by
  rw [con_apply, conV_fst]
  exact congrArg _ (Finset.sum_congr rfl fun y hy => congrArg Prod.fst (S.sev_sect_condPts hD x (Or.inl ⟨i, hy⟩)))

/-- **The constraints** at the additional points. -/
theorem con_snd (hD : CutVanishes D₀ X.condPts) (x : U × secF 𝒜 h 0) (z : X.K.pts) :
    (S.con x).2 z = (trL 𝒜.emb (X.K.type z).H (X.B.u z) (sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) 0 (z : X.Srf.S) x.2 + ξ x.1 z).2, fun _ => (sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) 0 (z : X.Srf.S) x.2 + ξ x.1 z).1) := by
  rw [con_apply, conV_snd, S.sev_sect_condPts hD x (Or.inr z.2)]

/-- The pairs `(k, w)` which satisfy the conditions. -/
abbrev Ker : Type := LinearMap.ker S.con.toLinearMap

instance : CompleteSpace S.Ker := S.con.isClosed_ker.completeSpace_coe

/-- `(k, w) ↦ (c k, σ k + w)`, with the constants as parameters of the chart. -/
def pre : (U × secF 𝒜 h 0) →L[ℝ] (SecSp 𝒜 h) 0 := (LinearMap.toContinuousLinearMap (X.constEquiv.symm.toLinearMap ∘ₗ c) ∘L .fst ℝ _ _).prod S.sect

/-- **The pairs which satisfy the conditions as variables of the chart**: `((0, 0, (c k, σ k + w)), 0)`. -/
def toK : S.Ker →L[ℝ] (KSrc X 𝒜 h) 0 := kIn X 𝒜 h ∘L kerProj X 𝒜 h 0 ∘L S.pre ∘L (LinearMap.ker S.con.toLinearMap).subtypeL

/-- **The section of these variables.** -/
theorem kerIncl_toK (x : S.Ker) : kerIncl X 𝒜 h 0 (S.toK x).1.2.2 = SecSp.mk (X.constEquiv.symm (c x.1.1)) (S.sect x.1) := kerIncl_proj ((conMap_sect (S.pre x.1)).2 x.2)

/-- **The parameters of these variables**: no gluing parameters, no variation of the domain, and the constants `c k`. -/
theorem toK_params (x : S.Ker) : (S.toK x).1.1 = 0 ∧ (S.toK x).1.2.1 = 0 ∧ (S.toK x).2 = 0 ∧ X.constEquiv (SecSp.par (kerIncl X 𝒜 h 0 (S.toK x).1.2.2)) = c x.1.1 :=
  ⟨rfl, rfl, rfl, by rw [S.kerIncl_toK]; exact X.constEquiv.apply_symm_apply _⟩

theorem lamOp_toK (x : S.Ker) : X.lamOp 𝒜 h (S.toK x) = (0, (c x.1.1, S.sect x.1)) := by
  rw [lamOp_apply, (S.toK_params x).2.2.2, S.kerIncl_toK]; rfl

theorem injective_toK (hc : Injective c) : Injective S.toK := fun x y e => by
  have e1 : SecSp.mk (X.constEquiv.symm (c x.1.1)) (S.sect x.1) = SecSp.mk (X.constEquiv.symm (c y.1.1)) (S.sect y.1) :=
    (S.kerIncl_toK x).symm.trans ((congrArg (fun p : (KSrc X 𝒜 h) 0 => kerIncl X 𝒜 h 0 p.1.2.2) e).trans (S.kerIncl_toK y))
  have k1 : x.1.1 = y.1.1 := hc (X.constEquiv.symm.injective (congrArg SecSp.par e1))
  have k2 : S.sect x.1 = S.sect y.1 := congrArg SecSp.sect e1
  refine Subtype.ext (Prod.ext k1 (sev_inj _ fun z => ?_))
  have k3 := congrArg (sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 z) k2
  rw [S.sev_sect, S.sev_sect, k1] at k3
  exact add_left_cancel k3

/-! ## 4. The splittings -/

variable [IsEmpty (FloorNode X.B)]

omit [Fintype (endSystem δ X.hB).Γ] in
/-- Without nodes every section vanishes at the points of the end system. -/
theorem surjective_incF : Surjective fun w : secF 𝒜 h 0 => SecSp.sect (incF 𝒜 h 0 w) := fun v => by
  obtain ⟨⟨a, w⟩, hw⟩ := (splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0).surjective v
  have ha : a = 0 := Subtype.ext (funext fun y => by
    refine a.2.1 y ?_
    rcases y.2 with h1 | ⟨e, he, -⟩
    · exact h1
    · exact isEmptyElim (⟨e, he⟩ : FloorNode X.B))
  refine ⟨w, ?_⟩
  rw [← hw, ha]; rfl

theorem surjective_con : Surjective S.con := fun z => by
  obtain ⟨v, hv⟩ := surjective_conV (X := X) (𝒜 := 𝒜) (h := h) z
  obtain ⟨w, hw⟩ := surjective_incF v
  refine ⟨(0, w), ?_⟩
  rw [con_apply, sect_apply, map_zero, zero_add, ← hv]
  exact congrArg _ hw

/-- **The splitting of the pairs `(k, w)` by the conditions.** -/
def splitU : (U × secF 𝒜 h 0) ≃L[ℝ] S.Ker × ((Fin (X.B.top + 1) → ℝ) × ((z : X.K.pts) → RN (X.K.type z).d × (Fin (levN X z) → ℝ))) := (exists_split_of_surjective S.con S.surjective_con).choose

theorem splitU_symm (x : S.Ker) : S.splitU.symm (x, 0) = x := (exists_split_of_surjective S.con S.surjective_con).choose_spec.1 x

theorem splitU_snd (x : U × secF 𝒜 h 0) : (S.splitU x).2 = S.con x := (exists_split_of_surjective S.con S.surjective_con).choose_spec.2 x

/-- **The variables of the chart which are pairs `(k, w)`** are those with `r = 0`, `v = 0` and constants in the image of `c`. -/
theorem mem_range_toK (p : (KSrc X 𝒜 h) 0) : p ∈ range S.toK ↔ p.1.1 = 0 ∧ p.2 = 0 ∧ X.constEquiv (SecSp.par (kerIncl X 𝒜 h 0 p.1.2.2)) ∈ LinearMap.range c := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨h1, -, h3, h4⟩ := S.toK_params x
    exact ⟨h1, h3, x.1.1, h4.symm⟩
  · rintro ⟨h1, h2, k, hk⟩
    obtain ⟨w, hw⟩ := surjective_incF (𝒜 := 𝒜) (h := h) (SecSp.sect (kerIncl X 𝒜 h 0 p.1.2.2) - S.σ k)
    have e1 : S.sect (k, w) = SecSp.sect (kerIncl X 𝒜 h 0 p.1.2.2) := by rw [sect_apply]; exact (congrArg (S.σ k + ·) hw).trans (add_sub_cancel _ _)
    have e2 : S.con (k, w) = 0 := by rw [con_apply, e1]; exact (conMap_sect _).1 (conMap_kerIncl _)
    refine ⟨⟨(k, w), e2⟩, Prod.ext (Prod.ext h1.symm (Prod.ext (Subsingleton.elim _ _) ?_)) h2.symm⟩
    have e3 : kerIncl X 𝒜 h 0 (S.toK ⟨(k, w), e2⟩).1.2.2 = kerIncl X 𝒜 h 0 p.1.2.2 := by
      rw [S.kerIncl_toK]
      exact Prod.ext ((congrArg X.constEquiv.symm hk).trans (X.constEquiv.symm_apply_apply _)) e1
    have e4 := congrArg (kerProj X 𝒜 h 0) e3
    rwa [kerProj_incl, kerProj_incl] at e4

/-- **A complement of finite dimension** for the pairs `(k, w)` in the variables of the chart. -/
theorem exists_splitK (hc : Injective c) : ∃ (d : ℕ) (e : (KSrc X 𝒜 h) 0 ≃L[ℝ] S.Ker × (Fin d → ℝ)), ∀ x, e.symm (x, 0) = S.toK x := by
  -- the constants modulo the common ones, as a map to `ℝ^d`
  let b := (Module.finBasis ℝ (((endSystem δ X.hB).Γ → ℝ × ℝ) ⧸ LinearMap.range c)).equivFun
  let φ₁ : (KSrc X 𝒜 h) 0 →L[ℝ] ((endSystem δ X.hB).Γ → ℝ × ℝ) := .fst ℝ _ _ ∘L .snd ℝ _ _ ∘L X.lamOp 𝒜 h
  let φ₂ : ((endSystem δ X.hB).Γ → ℝ × ℝ) →L[ℝ] (Fin (finrank ℝ (((endSystem δ X.hB).Γ → ℝ × ℝ) ⧸ LinearMap.range c)) → ℝ) := LinearMap.toContinuousLinearMap (b.toLinearMap ∘ₗ (LinearMap.range c).mkQ)
  let φ : (KSrc X 𝒜 h) 0 →L[ℝ] (Fin X.B.top → ℝ) × (X.𝓕.DefPar × (Fin (finrank ℝ (((endSystem δ X.hB).Γ → ℝ × ℝ) ⧸ LinearMap.range c)) → ℝ)) :=
    ((ContinuousLinearMap.fst ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0)) ∘L (ContinuousLinearMap.fst ℝ _ X.𝓕.DefPar)).prod ((ContinuousLinearMap.snd ℝ _ X.𝓕.DefPar).prod (φ₂ ∘L φ₁))
  have hφ₂ : ∀ z, φ₂ z = 0 ↔ z ∈ LinearMap.range c := fun z => by
    change b ((LinearMap.range c).mkQ z) = 0 ↔ _
    rw [map_eq_zero_iff b b.injective]
    exact Submodule.Quotient.mk_eq_zero _
  exact exists_split_fin S.toK (S.injective_toK hc) φ fun p => by
    rw [S.mem_range_toK, ← hφ₂]
    exact Prod.ext_iff.trans (and_congr Iff.rfl Prod.ext_iff)

end ConstLift

end SFT
