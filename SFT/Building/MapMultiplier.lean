import SFT.Building.FormEndOps
import SFT.Building.MapSuperposition
import SFT.Building.CRCoreNodes
import SFT.Building.FormsAlong

/-!
# Multiplication of the forms by functions of an sc-smooth family of maps

Compare Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 11.2; *Polyfold and SFT Notes II* (arXiv 1808.04939), §3.7.

Let `w_p : S ∖ W → V`, `p ∈ U`, be a family of maps of class `(3 + m, δ_m)` for `p` of level `m`, asymptotic to loops which depend on finitely many parameters, and let
`c : V → End_ℂ(F)` be smooth. Then `(p, ξ) ↦ c(w_p) ξ` is sc-smooth on the forms `ξ` of class `(2 + m + i, δ_{m+i})`, for `i = 0` and for `i = 1`. The reason is
`H^{3+m} · H^{2+m+i} ⊂ H^{2+m+i}` for `i ≤ 1` in dimension two.

* `exists_mul_fnC`: the statement on a half-cylinder, with values at every point.
* **`EndSystem.exists_bilin`**: multiplication of the forms of level `m'` by the maps of level `m`, `2 + m' ≤ 3 + m`, is bilinear and bounded.
* **`EndSystem.IsEndRead`**, **`EndSystem.MapFamily`**: sc-smooth families of maps asymptotic to loops.
* **`MapFamily.exists_mul`**: the statement on the surface, for both filtrations.
* **`MapFamily.mulFam`**, `ev_mulFam`, `isScSmooth_mulFam`, **`isScSmooth_mulFam_shift`**, `mulFam_mem`: the map `(p, ξ) ↦ c(w_p) ξ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (fstSc sndSc S1)
open SFT.Orbit (SobModel SmT)

noncomputable section

namespace SFT

/-! ## 1. One half-cylinder -/

section Half

variable {I J : Set ℝ} {E₁ E₂ : ScBanach} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

/-- **`(p, h, ξ) ↦ A(p, t, h) ξ`** on a half-cylinder, with the values at every point. -/
theorem exists_mul_fnC (hI : HalfSet I J) (M : SobModel I E₁) (N : SobModel I E₂) (h1 : ∀ m, 3 ≤ M.k m) (h2 : ∀ m, 2 ≤ N.k m)
    (h3 : ∀ m, N.k m ≤ M.k m) {A : κ' → κ → P × ℝ × (ι → ℝ) → ℝ} (hA : ∀ i j, SmT (A i j)) :
    ∃ T : ((ScBanach.const P).prod ((vecSc ι E₁).prod (vecSc κ E₂))) 0 → (vecSc κ' E₂) 0, IsScSmooth univ T ∧
      ∀ (p : P) (h : (vecSc ι E₁) 0) (ξ : (vecSc κ E₂) 0) i (s : J) (t : ℝ), fnC J N (h2 0) (T (p, h, ξ) i) (s, (t : S1)) =
        ∑ j, A i j (p, t, fun l => fnC J M ((by norm_num : 2 ≤ 3).trans (h1 0)) (h l) (s, (t : S1))) * fnC J N (h2 0) (ξ j) (s, (t : S1)) := by
  refine ⟨M.mulSc N hA h1 h2 h3, M.isScSmooth_mulSc N hA h1 h2 h3, fun p h ξ i s t => ?_⟩
  have h1' : 2 ≤ M.k 0 := (by norm_num : 2 ≤ 3).trans (h1 0)
  have hc1 : ∀ l, Continuous fun x : J × ℝ => fnC J M h1' (h l) (x.1, (x.2 : S1)) := fun l =>
    (continuous_restrC (J := J) (M.δ_nonneg 0) h1' (M.lift (h l))).comp (continuous_fst.prodMk (AddCircle.continuous_mk' 1 |>.comp continuous_snd))
  have hc2 : ∀ j, Continuous fun x : J × ℝ => fnC J N (h2 0) (ξ j) (x.1, (x.2 : S1)) := fun j =>
    (continuous_restrC (J := J) (N.δ_nonneg 0) (h2 0) (N.lift (ξ j))).comp (continuous_fst.prodMk (AddCircle.continuous_mk' 1 |>.comp continuous_snd))
  refine EndSystem.fnC_eq_of_ae_lift N hI (h2 0) _ (f := fun s t => ∑ j, A i j (p, t, fun l => fnC J M h1' (h l) (s, (t : S1))) * fnC J N (h2 0) (ξ j) (s, (t : S1)))
    ?_ (fun s t => ?_) ?_ s t
  · exact continuous_finsetSum _ fun j _ => ((hA i j).smooth.continuous.comp
      (continuous_const.prodMk (continuous_snd.prodMk (continuous_pi hc1)))).mul (hc2 j)
  · simp only [(hA i _).periodic, AddCircle.coe_add_period]
  · have e1 : ∀ᵐ y ∂Polyfold.CylinderSobolev.cyl, ∀ l, H.val (M.lift (m := 0) (h l)) y = repC h1' (M.lift (m := 0) (h l)) (y.1, (y.2 : S1)) := ae_all_iff.2 fun l => repC_ae h1' _
    have e2 : ∀ᵐ y ∂Polyfold.CylinderSobolev.cyl, ∀ j, H.val (N.lift (m := 0) (ξ j)) y = repC (h2 0) (N.lift (m := 0) (ξ j)) (y.1, (y.2 : S1)) := ae_all_iff.2 fun j => repC_ae (h2 0) _
    filter_upwards [M.fn_mulSc N hA h1 h2 h3 p h ξ i, e1, e2] with y a1 a2 a3 hy
    refine (a1 hy).trans (Finset.sum_congr rfl fun j _ => ?_)
    have a4 : (fun l => M.fn (m := 0) (h l) y) = fun l => fnC J M h1' (h l) (⟨y.1, hI.sub hy⟩, (y.2 : S1)) := funext a2
    rw [a4]
    exact congrArg (A i j (p, y.2, fun l => fnC J M h1' (h l) (⟨y.1, hI.sub hy⟩, (y.2 : S1))) * ·) (a3 j)

end Half

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-! ## 2. The bilinear multiplication -/

section Bilin

/-- The complex linear part `½ (A - J₀ A J₀)` of `A`. -/
def linPart (J₀ : F →L[ℝ] F) : (F →L[ℝ] F) →L[ℝ] F →L[ℝ] F :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ - (ContinuousLinearMap.compL ℝ F F F J₀) ∘L (ContinuousLinearMap.compL ℝ F F F).flip J₀)

lemma linPart_apply (J₀ A : F →L[ℝ] F) (v : F) : linPart J₀ A v = (1 / 2 : ℝ) • (A v - J₀ (A (J₀ v))) := rfl

lemma linPart_comm {J₀ : F →L[ℝ] F} (h : ∀ v, J₀ (J₀ v) = -v) (A : F →L[ℝ] F) (v : F) : linPart J₀ A (J₀ v) = J₀ (linPart J₀ A v) := by
  simp only [linPart_apply, map_smul, map_sub, h, map_neg]
  congr 1; abel

lemma linPart_eq {J₀ : F →L[ℝ] F} (h : ∀ v, J₀ (J₀ v) = -v) {A : F →L[ℝ] F} (hA : ∀ v, A (J₀ v) = J₀ (A v)) : linPart J₀ A = A := by
  ext v
  rw [linPart_apply, hA, h, sub_neg_eq_add, ← two_smul ℝ (A v), smul_smul]
  norm_num

namespace EndSystem

variable {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v)

/-- The maps of level `m` with values in `End(F)` are coefficients of class `3 + m`. -/
theorem isLoopCoeff_linPart {m : ℕ} {a : X.S → F →L[ℝ] F} (ha : a ∈ W.maps (F →L[ℝ] F) 3 (Nat.le_succ 2) m) : W.IsLoopCoeff (3 + m) fun y => linPart J₀ (a y) := by
  have h1 := maps_clm ha (linPart J₀)
  refine ⟨fun y hy => hloc_of_mem h1 hy, fun x hx => ?_⟩
  obtain ⟨φ, hφ, h2⟩ := (mem_maps.1 h1).2.2.2.1 x hx
  exact ⟨φ, hφ, W.w m x, fun _ => linPart J₀ (a x), contDiff_const, fun _ => rfl, h2⟩

/-- **The product `H^{3+m,δ_m} × H^{2+m',δ_{m'}} → H^{2+m',δ_{m'}}`**, `2 + m' ≤ 3 + m`, for forms on the surface, is bounded. -/
theorem exists_bilin (W : EndSystem X) {m m' : ℕ} (hm : 2 + m' ≤ 3 + m) :
    ∃ T : (W.sp (F →L[ℝ] F) 3 (Nat.le_succ 2)) m →L[ℝ] ((EndBundle.const W J₀ hJ).sp 2 le_rfl) m' →L[ℝ] ((EndBundle.const W J₀ hJ).sp 2 le_rfl) m',
      ∀ a ξ y, (EndBundle.const W J₀ hJ).ev le_rfl m' y (T a ξ) = linPart J₀ (W.ev _ (Nat.le_succ 2) m y a) ∘L (EndBundle.const W J₀ hJ).ev le_rfl m' y ξ := by
  set B := EndBundle.const W J₀ hJ
  have h1 : ∀ a : (W.sp (F →L[ℝ] F) 3 (Nat.le_succ 2)) m, ∃ T : (B.sp 2 le_rfl) m' →L[ℝ] (B.sp 2 le_rfl) m',
      ∀ v y, B.ev le_rfl m' y (T v) = linPart J₀ (W.ev _ (Nat.le_succ 2) m y a) ∘L B.ev le_rfl m' y v := fun a =>
    (isLoopCoeff_linPart (J₀ := J₀) (ev_mem a)).exists_levelOp B B (by omega) le_rfl hm fun y _ v => linPart_comm hJ _ v
  choose T hT using h1
  let L : (W.sp (F →L[ℝ] F) 3 (Nat.le_succ 2)) m →ₗ[ℝ] (B.sp 2 le_rfl) m' →L[ℝ] (B.sp 2 le_rfl) m' :=
    { toFun := T
      map_add' := fun a b => ContinuousLinearMap.ext fun v => B.ev_inj fun y => by
        rw [_root_.add_apply, map_add, hT, hT, hT, map_add, map_add, ContinuousLinearMap.add_comp]
      map_smul' := fun r a => ContinuousLinearMap.ext fun v => B.ev_inj fun y => by
        rw [RingHom.id_apply, _root_.smul_apply, map_smul, hT, hT, map_smul, map_smul, ContinuousLinearMap.smul_comp] }
  refine ⟨⟨L, L.continuous_of_seq_closed_graph fun v x S hv hS => ContinuousLinearMap.ext fun ξ => B.ev_inj fun y => ?_⟩, hT⟩
  have h2 : Tendsto (fun n => B.ev le_rfl m' y (L (v n) ξ)) atTop (𝓝 (B.ev le_rfl m' y (S ξ))) :=
    ((B.ev le_rfl m' y).continuous.tendsto _).comp (((ContinuousLinearMap.apply ℝ _ ξ).continuous.tendsto S).comp hS)
  have h3 : Tendsto (fun n => linPart J₀ (W.ev _ (Nat.le_succ 2) m y (v n)) ∘L B.ev le_rfl m' y ξ) atTop
      (𝓝 (linPart J₀ (W.ev _ (Nat.le_succ 2) m y x) ∘L B.ev le_rfl m' y ξ)) :=
    ((((ContinuousLinearMap.compL ℝ E2 F F).flip (B.ev le_rfl m' y ξ)).continuous.comp
      ((linPart J₀).continuous.comp (W.ev (F →L[ℝ] F) (Nat.le_succ 2) m y).continuous)).tendsto x).comp hv
  refine tendsto_nhds_unique h2 (h3.congr fun n => (hT _ _ _).symm) |>.trans (hT _ _ _).symm

/-- The multiplication is sc-smooth for the levels `(m, m)` and `(m, m + 1)`. -/
theorem exists_bilinSc (W : EndSystem X) :
    (∃ T : ((W.sp (F →L[ℝ] F) 3 (Nat.le_succ 2)).prod ((EndBundle.const W J₀ hJ).sp 2 le_rfl)) 0 → ((EndBundle.const W J₀ hJ).sp 2 le_rfl) 0,
      IsScSmooth univ T ∧ ∀ a ξ y, (EndBundle.const W J₀ hJ).ev le_rfl 0 y (T (a, ξ)) =
        linPart J₀ (W.ev _ (Nat.le_succ 2) 0 y a) ∘L (EndBundle.const W J₀ hJ).ev le_rfl 0 y ξ) ∧
    ∃ T : ((W.sp (F →L[ℝ] F) 3 (Nat.le_succ 2)).prod ((EndBundle.const W J₀ hJ).sp 2 le_rfl).shift) 0 → ((EndBundle.const W J₀ hJ).sp 2 le_rfl).shift 0,
      IsScSmooth univ T ∧ ∀ a (ξ : ((EndBundle.const W J₀ hJ).sp 2 le_rfl) 1) y, (EndBundle.const W J₀ hJ).ev le_rfl 1 y (T (a, ξ)) =
        linPart J₀ (W.ev _ (Nat.le_succ 2) 0 y a) ∘L (EndBundle.const W J₀ hJ).ev le_rfl 1 y ξ := by
  set B := EndBundle.const W J₀ hJ
  constructor
  · choose T hT using fun m => W.exists_bilin hJ (m := m) (m' := m) (by omega)
    refine ⟨fun q => T 0 q.1 q.2, (SobModel.isScSmooth_of_levels (E := (W.sp (F →L[ℝ] F) 3 (Nat.le_succ 2)).prod (B.sp 2 le_rfl)) (F := B.sp 2 le_rfl)
      (fun m q => T m q.1 q.2) (fun m q => B.ev_inj fun y => ?_) fun m => ((T m).contDiff.comp contDiff_fst).clm_apply contDiff_snd).1, hT 0⟩
    rw [EndBundle.ev_base, hT, ScBanach.prod_toBase, hT, EndBundle.ev_base, ev_toBase]
  · choose T hT using fun m => W.exists_bilin hJ (m := m) (m' := m + 1) (by omega)
    refine ⟨fun q => T 0 q.1 q.2, (SobModel.isScSmooth_of_levels (E := (W.sp (F →L[ℝ] F) 3 (Nat.le_succ 2)).prod (B.sp 2 le_rfl).shift) (F := (B.sp 2 le_rfl).shift)
      (fun m q => T m q.1 q.2) (fun m q => (B.sp 2 le_rfl).toBase_injective 1 ?_) fun m => ((T m).contDiff.comp contDiff_fst).clm_apply contDiff_snd).1, hT 0⟩
    refine ((B.sp 2 le_rfl).shift_toBase m _).symm.trans (B.ev_inj fun y => ?_)
    have h1 : B.ev le_rfl 1 y ((B.sp 2 le_rfl).shift.toBase m q.2) = B.ev le_rfl (m + 1) y q.2 := by
      rw [← B.ev_base, ← (B.sp 2 le_rfl).shift_toBase, B.ev_base]
    rw [B.ev_base, B.ev_base, hT, ScBanach.prod_toBase, hT, ev_toBase, h1]

end EndSystem

end Bilin

/-! ## 3. Families of maps -/

section Family

open Classical in
/-- A cut-off `κ(z)` on a disc as a function on the surface. -/
def surfCut (κ : ℂ → ℝ) (φ : OpenPartialHomeomorph X.S ℂ) (y : X.S) : ℝ := if y ∈ φ.source then κ (φ y) else 0

namespace EndSystem

variable {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S}

lemma surfCut_eq_zero {κ : ℂ → ℝ} (hκ : W.IsCut x κ) {y : X.S} (hy : y ∉ φ.symm '' closedBall 0 1) : surfCut κ φ y = 0 := by
  rw [surfCut]
  split_ifs with hs
  · refine hκ.zero _ ?_
    by_contra hcon
    exact hy ⟨φ y, mem_closedBall_zero_iff.2 (not_le.1 hcon).le, φ.left_inv hs⟩
  · rfl

lemma isClosed_diskImage (h : W.IsDisk φ x) : IsClosed (φ.symm '' closedBall 0 1) :=
  ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (φ.continuousOn_symm.mono h.target)).isClosed

theorem contMDiff_surfCut (h : W.IsDisk φ x) {κ : ℂ → ℝ} (hκ : W.IsCut x κ) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (surfCut κ φ) := fun y => by
  by_cases hy : y ∈ φ.source
  · have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun z => κ (φ z)) y :=
      ContMDiffAt.comp (g := κ) y hκ.smooth.contMDiff.contMDiffAt (h.hol.smooth y hy)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [φ.open_source.mem_nhds hy] with z hz
    exact if_pos hz
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have h1 : y ∉ φ.symm '' closedBall 0 1 := by
      rintro ⟨z, hz, rfl⟩
      exact hy (φ.map_target (h.target hz))
    filter_upwards [(isClosed_diskImage h).isOpen_compl.mem_nhds h1] with z hz
    exact surfCut_eq_zero hκ hz

lemma surfCut_near (h : W.IsDisk φ x) : ∀ᶠ y in 𝓝 x, surfCut neckCut φ y = 1 := by
  have h1 : φ ⁻¹' ball 0 (Real.exp (-2 * Real.pi)) ∈ 𝓝 x :=
    (φ.continuousAt h.hol.1).preimage_mem_nhds (by rw [h.hol.2.1]; exact ball_mem_nhds _ (Real.exp_pos _))
  filter_upwards [h1, φ.open_source.mem_nhds h.hol.1] with y hy hys
  rw [surfCut, if_pos hys, neckCut_eq_one (mem_ball_zero_iff.1 hy).le]

/-- **The family `w_p` is asymptotic to loops at the end `x`**: `w_p(s, t) = q(a(p), t) + h_p(s, t)` in the polar coordinates of the disc, `s ≥ 0`, where `q` is a smooth family of loops,
`a(p)` are finitely many parameters, and `h_p` is of class `(3 + m, ·)` for `p` of level `m` and sc-smooth in `p`. One may use negative polar coordinates `(s, t) = -(s', t')`. -/
def IsEndRead {Z : ScBanach} (U : Set (Z 0)) {V P : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup P] [NormedSpace ℝ P]
    (φ : OpenPartialHomeomorph X.S ℂ) (w : Z 0 → X.S → V) (a : Z 0 → P) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (crd : V ≃L[ℝ] (ι → ℝ)) (ε : ℝ) (I J : Set ℝ) (_ : IsSide ε I J) (_ : MeasurableSet I) (E : ScBanach) (M : SobModel I E)
    (hk : ∀ m, 3 + m ≤ M.k m) (q : P × ℝ → V) (h : Z 0 → (vecSc ι E) 0), ContDiff ℝ ∞ q ∧ (∀ p t, q (p, t + 1) = q (p, t)) ∧
      IsScSmooth (E := Z) (F := vecSc ι E) U h ∧ ∀ p ∈ U, ∀ (s : J) (t : ℝ), w p (X.polar φ (ε * s, ε * t)) =
        q (a p, t) + crd.symm fun i => fnC J M ((by omega : 2 ≤ 3 + 0).trans (hk 0)) (h p i) (s, (t : S1))

/-- **An sc-smooth family of maps** `w_p : S ∖ W → V`, `p ∈ U`: discs with disjoint closures at the points of `W`; a map `w_p = f_p` off the discs `{s ≥ 1}`, with `f_p` in the space of
maps of order `3` and sc-smooth in `p`; and at every point of `W` the family is asymptotic to loops. -/
structure MapFamily (W : EndSystem X) (Z : ScBanach) (U : Set (Z 0)) (V P : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] where
  w : Z 0 → X.S → V
  φ : X.S → OpenPartialHomeomorph X.S ℂ
  disk : ∀ x ∈ W.pts, W.IsDisk (φ x) x
  disj : ∀ x ∈ W.pts, ∀ x' ∈ W.pts, x ≠ x' → Disjoint ((φ x).symm '' closedBall 0 1) ((φ x').symm '' closedBall 0 1)
  par : Z 0 → P
  par_smooth : IsScSmooth (E := Z) (F := ScBanach.const P) U par
  core : Z 0 → (W.sp V 3 (Nat.le_succ 2)) 0
  core_smooth : IsScSmooth (E := Z) (F := W.sp V 3 (Nat.le_succ 2)) U core
  core_eq : ∀ p ∈ U, ∀ y ∉ W.pts, (∀ x ∈ W.pts, y ∈ (φ x).source → Real.exp (-2 * Real.pi) < ‖φ x y‖) → w p y = W.ev V (Nat.le_succ 2) 0 y (core p)
  ends : ∀ x ∈ W.pts, IsEndRead U (φ x) w par

/-! ## 4. The product near an end -/

section End

variable {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) {κ : Type} [Fintype κ] {ε : ℝ} {I J : Set ℝ} {hs : IsSide ε I J}
  {E₂ : ScBanach} {N : SobModel I E₂} {hk : ∀ m, 2 ≤ N.k m} {e : F ≃L[ℝ] (κ → ℝ)}

local notation "BJ" => EndBundle.const W J₀ hJ

/-- The values of `η(c ρ(v))`, for a complex linear `c`: this is `β(s) c(y) v(y)` on the disc. -/
theorem ev_eta_mul (h : W.IsDisk φ x) (hx : x ∈ W.pts) (A : FormOps BJ le_rfl φ x neckCut hs N hk e) {C : X.S → F →L[ℝ] F}
    (hC : ∀ y v, C y (J₀ v) = J₀ (C y v)) {m : ℕ} (v : ((BJ).sp 2 le_rfl) m) (ζ : (vecSc κ E₂) m)
    (hζ : ∀ i (s : J) (t : ℝ), fnC J N (hk m) (ζ i) (s, (t : S1)) =
      e (C (X.polar φ (ε * s, ε * t)) (e.symm fun j => fnC J N (hk m) (A.ρ m v j) (s, (t : S1)))) i) {y : X.S} (hy : y ∉ W.pts) :
    (BJ).ev le_rfl m y (A.η m ζ) = surfCut neckCut φ y • (C y ∘L (BJ).ev le_rfl m y v) := by
  by_cases hd : y ∈ φ.symm '' closedBall 0 1
  · obtain ⟨z, hz, rfl⟩ := hd
    have hz0 : z ≠ 0 := by
      rintro rfl
      refine hy ?_
      have h1 := φ.left_inv h.hol.1
      rw [h.hol.2.1] at h1
      rwa [h1]
    obtain ⟨p, rfl, -⟩ := exists_expPolar_eq hz0
    have hp : 0 ≤ p.1 := by
      rw [mem_closedBall_zero_iff, GWMemoir.norm_expPolar, Real.exp_le_one_iff] at hz
      nlinarith [Real.pi_pos]
    change (BJ).ev le_rfl m (X.polar φ p) _ = surfCut neckCut φ (X.polar φ p) • (C (X.polar φ p) ∘L (BJ).ev le_rfl m (X.polar φ p) v)
    obtain ⟨u, h1, h2⟩ := A.η_apply m ζ p hp
    have hsg := hs.sign.mul_self
    have hq : (ε * (⟨ε * p.1, (hs.mem _).2 hp⟩ : J), ε * (ε * p.2)) = p := Prod.ext
      (by change ε * (ε * p.1) = p.1; rw [← mul_assoc, hsg, one_mul]) (by change ε * (ε * p.2) = p.2; rw [← mul_assoc, hsg, one_mul])
    set u₀ := (BJ).ev le_rfl m (X.polar φ p) v (X.ds φ (X.polar φ p)) with hu₀
    have h3 : (e.symm fun j => fnC J N (hk m) (A.ρ m v j) (⟨ε * p.1, (hs.mem _).2 hp⟩, ((ε * p.2 : ℝ) : S1))) = ε • u₀ := by
      refine e.injective ?_
      rw [e.apply_symm_apply, map_smul]
      funext j
      rw [A.ρ_apply, hq]; rfl
    have h4 : u = neckCut (expPolar p) • C (X.polar φ p) u₀ := e.injective (funext fun i => by
      rw [h2 hp, hζ, h3, hq, map_smul, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      linear_combination (neckCut (expPolar p) * e (C (X.polar φ p) u₀) i) * hsg)
    have h5 : surfCut neckCut φ (X.polar φ p) = neckCut (expPolar p) := by rw [surfCut, if_pos (h.polar_mem hp), h.apply_polar hp]
    have h6 : φ (X.polar φ p) ≠ 0 := by rw [h.apply_polar hp]; exact expPolar_ne_zero p
    rw [h1, h4, h5, ← EndBundle.antiForm_eq ((BJ).ev_mem_forms v).1 (h.polar_notMem hp) h.hol (h.polar_mem hp) h6, map_smul]
    refine congrArg _ (ContinuousLinearMap.ext fun t => ?_)
    rw [ContinuousLinearMap.comp_apply, EndBundle.antiForm_apply, EndBundle.antiForm_apply, map_sub, map_smul, map_smul]
    exact congrArg₂ (· - ·) rfl (congrArg _ (hC _ _).symm)
  · rw [surfCut_eq_zero (isCut_neckCut hx) hd, zero_smul]
    exact A.eta_off m ζ hd

/-- The product near the end `x`, as a map on `U × F_0` and on `U × F_1`. -/
theorem IsEndRead.exists_mul (h : W.IsDisk φ x) (hx : x ∈ W.pts) {Z : ScBanach} {D : Set (Z 0)} {U : Set (Z 0)} (hU : IsRelOpenInQuadrant Z D U)
    {V P : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {w : Z 0 → X.S → V} {a : Z 0 → P} (hr : IsEndRead U φ w a) (ha : IsScSmooth (E := Z) (F := ScBanach.const P) U a)
    {c : V → F →L[ℝ] F} (hc : ContDiff ℝ ∞ c) (hcJ : ∀ q v, c q (J₀ v) = J₀ (c q v)) :
    (∃ T : Z 0 × ((BJ).sp 2 le_rfl) 0 → ((BJ).sp 2 le_rfl) 0, IsScSmooth (E := Z.prod ((BJ).sp 2 le_rfl)) (F := (BJ).sp 2 le_rfl) (U ×ˢ univ) T ∧
      ∀ p ∈ U, ∀ ξ, ∀ y ∉ W.pts, (BJ).ev le_rfl 0 y (T (p, ξ)) = surfCut neckCut φ y • (c (w p y) ∘L (BJ).ev le_rfl 0 y ξ)) ∧
    ∃ T : Z 0 × ((BJ).sp 2 le_rfl) 1 → ((BJ).sp 2 le_rfl) 1, IsScSmooth (E := Z.prod ((BJ).sp 2 le_rfl).shift) (F := ((BJ).sp 2 le_rfl).shift) (U ×ˢ univ) T ∧
      ∀ p ∈ U, ∀ ξ, ∀ y ∉ W.pts, (BJ).ev le_rfl 1 y (T (p, ξ)) = surfCut neckCut φ y • (c (w p y) ∘L (BJ).ev le_rfl 1 y ξ) := by
  classical
  obtain ⟨ι, _, crd, ε, I, J, hs, hI, E, M, hk, q, g, hq, hper, hg, hw⟩ := hr
  let κ := Fin (Module.finrank ℝ F)
  let e : F ≃L[ℝ] (κ → ℝ) := (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  let N := SobModel.restr 2 (fun m => W.w m x) (W.pos x).le (W.mono x) I hI
  have hN : ∀ m, 2 ≤ N.k m := fun m => Nat.le_add_right 2 m
  obtain ⟨A⟩ := exists_formOps BJ h hx (isCut_neckCut hx) hs (M := N) hN e le_rfl (fun _ => rfl) fun _ => rfl
  let G : κ → κ → P × ℝ × (ι → ℝ) → ℝ := fun i j z => e (c (q (z.1, z.2.1) + crd.symm z.2.2) (e.symm (Pi.single j 1))) i
  have hG : ∀ i j, SmT (G i j) := fun i j => by
    refine ⟨?_, fun p t z => by simp only [G, hper]⟩
    have h1 : ContDiff ℝ ∞ fun z : P × ℝ × (ι → ℝ) => c (q (z.1, z.2.1) + crd.symm z.2.2) :=
      hc.comp ((hq.comp (by fun_prop)).add (crd.symm.contDiff.comp (by fun_prop)))
    exact contDiff_pi.1 (e.contDiff.comp (h1.clm_apply contDiff_const)) i
  have hsum : ∀ z (v : κ → ℝ) i, ∑ j, G i j z * v j = e (c (q (z.1, z.2.1) + crd.symm z.2.2) (e.symm v)) i := fun z v i => by
    have h1 : v = ∑ j, v j • (Pi.single j (1 : ℝ) : κ → ℝ) := by
      funext l
      rw [Finset.sum_apply, Finset.sum_eq_single l]
      · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      · intro j _ hj
        rw [Pi.smul_apply, Pi.single_eq_of_ne hj.symm, smul_zero]
      · exact fun h => absurd (Finset.mem_univ l) h
    conv_rhs => rw [h1]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hMk : 2 ≤ M.k 0 := (by omega : 2 ≤ 3 + 0).trans (hk 0)
  have hval : ∀ p ∈ U, ∀ (s : J) (t : ℝ), c (w p (X.polar φ (ε * s, ε * t))) =
      c (q (a p, t) + crd.symm fun i => fnC J M hMk (g p i) (s, (t : S1))) := fun p hp s t => by rw [hw p hp s t]
  constructor
  · obtain ⟨T, hT, hT'⟩ := exists_mul_fnC (P := P) hs.half M N (fun m => (Nat.le_add_right 3 m).trans (hk m)) hN
      (fun m => (show 2 + m ≤ 3 + m by omega).trans (hk m)) hG
    have hd := (hU.prod_univ ((BJ).sp 2 le_rfl)).isScDomain
    have h1 := (fstSc Z ((BJ).sp 2 le_rfl)).isScSmooth hd
    have h2 := (sndSc Z ((BJ).sp 2 le_rfl)).isScSmooth hd
    refine ⟨fun z => A.η 0 (T (a z.1, g z.1, A.ρ 0 z.2)), ?_, fun p hp ξ y hy => ?_⟩
    · refine IsScSmooth.comp hd (isScDomain_univ _) (A.η.isScSmooth (isScDomain_univ _)) ?_ (mapsTo_univ _ _)
      refine IsScSmooth.comp hd (isScDomain_univ _) hT ?_ (mapsTo_univ _ _)
      refine IsScSmooth.scPair hd (F := ScBanach.const P) (IsScSmooth.comp hd hU.isScDomain ha h1 fun z hz => hz.1) ?_
      exact IsScSmooth.scPair hd (IsScSmooth.comp hd hU.isScDomain hg h1 fun z hz => hz.1)
        (IsScSmooth.comp hd (isScDomain_univ _) (A.ρ.isScSmooth (isScDomain_univ _)) h2 (mapsTo_univ _ _))
    · refine ev_eta_mul hJ h hx A (C := fun y => c (w p y)) (fun y v => hcJ _ v) ξ _ (fun i s t => ?_) hy
      rw [hval p hp]
      exact (hT' (a p) (g p) (A.ρ 0 ξ) i s t).trans (hsum (a p, t, _) _ i)
  · obtain ⟨T, hT, hT'⟩ := exists_mul_fnC (P := P) hs.half M N.shift (fun m => (Nat.le_add_right 3 m).trans (hk m)) (fun m => hN (m + 1))
      (fun m => (show 2 + (m + 1) ≤ 3 + m by omega).trans (hk m)) hG
    have hd := (hU.prod_univ ((BJ).sp 2 le_rfl).shift).isScDomain
    have h1 := (fstSc Z ((BJ).sp 2 le_rfl).shift).isScSmooth hd
    have h2 := (sndSc Z ((BJ).sp 2 le_rfl).shift).isScSmooth hd
    refine ⟨fun z => A.η 1 (T (a z.1, g z.1, A.ρ 1 z.2)), ?_, fun p hp ξ y hy => ?_⟩
    · refine IsScSmooth.comp hd (isScDomain_univ _) (A.η.shift.isScSmooth (isScDomain_univ _)) ?_ (mapsTo_univ _ _)
      refine IsScSmooth.comp hd (isScDomain_univ _) hT ?_ (mapsTo_univ _ _)
      refine IsScSmooth.scPair hd (F := ScBanach.const P) (IsScSmooth.comp hd hU.isScDomain ha h1 fun z hz => hz.1) ?_
      exact IsScSmooth.scPair hd (IsScSmooth.comp hd hU.isScDomain hg h1 fun z hz => hz.1)
        (IsScSmooth.comp hd (isScDomain_univ _) (A.ρ.shift.isScSmooth (isScDomain_univ _)) h2 (mapsTo_univ _ _))
    · refine ev_eta_mul hJ h hx A (C := fun y => c (w p y)) (fun y v => hcJ _ v) ξ _ (fun i s t => ?_) hy
      rw [hval p hp]
      exact (hT' (a p) (g p) (A.ρ 1 ξ) i s t).trans (hsum (a p, t, _) _ i)

end End

/-! ## 5. The product on the surface -/

section Surface

variable {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) {Z : ScBanach} {D U : Set (Z 0)}
  {V P : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

local notation "BJ" => EndBundle.const W J₀ hJ

/-- Two forms are equal if they are equal off the points of `W`. -/
theorem ev_ext {m : ℕ} {ξ ξ' : ((BJ).sp 2 le_rfl) m} (h : ∀ y ∉ W.pts, (BJ).ev le_rfl m y ξ = (BJ).ev le_rfl m y ξ') : ξ = ξ' :=
  (BJ).ev_inj fun y => by
    by_cases hy : y ∈ W.pts
    · rw [((BJ).ev_mem_forms _).1.zero y hy, ((BJ).ev_mem_forms _).1.zero y hy]
    · exact h y hy

namespace MapFamily

variable (𝓕 : MapFamily W Z U V P)

/-- The cut-off to the complement of the discs. -/
def coreCut (y : X.S) : ℝ := 1 - ∑ x ∈ W.finite_pts.toFinset, surfCut neckCut (𝓕.φ x) y

lemma contMDiff_coreCut : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ 𝓕.coreCut :=
  contMDiff_const.sub (contMDiff_finsetSum fun x hx => contMDiff_surfCut (𝓕.disk x (W.finite_pts.mem_toFinset.1 hx)) (isCut_neckCut (W.finite_pts.mem_toFinset.1 hx)))

lemma coreCut_eq_zero {x : X.S} (hx : x ∈ W.pts) {y : X.S} (h : surfCut neckCut (𝓕.φ x) y = 1) : 𝓕.coreCut y = 0 := by
  have h1 : y ∈ (𝓕.φ x).symm '' closedBall 0 1 := by
    by_contra hc
    rw [surfCut_eq_zero (isCut_neckCut hx) hc] at h
    exact zero_ne_one h
  rw [coreCut, Finset.sum_eq_single x, h, sub_self]
  · intro x' hx' hne
    have hx' := W.finite_pts.mem_toFinset.1 hx'
    exact surfCut_eq_zero (isCut_neckCut hx') fun h2 => Set.disjoint_left.1 (𝓕.disj x hx x' hx' hne.symm) h1 h2
  · exact fun h2 => absurd (W.finite_pts.mem_toFinset.2 hx) h2

lemma disjoint_tsupport_coreCut : Disjoint (tsupport 𝓕.coreCut) W.pts := by
  refine Set.disjoint_right.2 fun x hx => ?_
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [surfCut_near (𝓕.disk x hx)] with y hy
  exact 𝓕.coreCut_eq_zero hx hy

/-- Where the cut-off is not zero, `w_p` is given by the map `f_p`. -/
lemma w_eq_core {p : Z 0} (hp : p ∈ U) {y : X.S} (hy : y ∉ W.pts) (h : 𝓕.coreCut y ≠ 0) : 𝓕.w p y = W.ev V (Nat.le_succ 2) 0 y (𝓕.core p) := by
  refine 𝓕.core_eq p hp y hy fun x hx hs => lt_of_not_ge fun hle => h (𝓕.coreCut_eq_zero hx ?_)
  rw [surfCut, if_pos hs, neckCut_eq_one hle]

variable {c : V → F →L[ℝ] F} (hc : ContDiff ℝ ∞ c) (hcJ : ∀ q v, c q (J₀ v) = J₀ (c q v))
include hc hcJ

/-- **Multiplication of forms by functions of a family of maps**: `(p, ξ) ↦ c(w_p) ξ` is sc-smooth for `ξ` of class `(2 + m, δ_m)`, and for `ξ` of class `(2 + m + 1, δ_{m+1})`, over `p` of
level `m`, where `w_p` is of class `(3 + m, δ_m)`. -/
theorem exists_mul (hU : IsRelOpenInQuadrant Z D U) :
    (∃ T : Z 0 × ((BJ).sp 2 le_rfl) 0 → ((BJ).sp 2 le_rfl) 0, IsScSmooth (E := Z.prod ((BJ).sp 2 le_rfl)) (F := (BJ).sp 2 le_rfl) (U ×ˢ univ) T ∧
      ∀ p ∈ U, ∀ ξ, ∀ y ∉ W.pts, (BJ).ev le_rfl 0 y (T (p, ξ)) = c (𝓕.w p y) ∘L (BJ).ev le_rfl 0 y ξ) ∧
    ∃ T : Z 0 × ((BJ).sp 2 le_rfl) 1 → ((BJ).sp 2 le_rfl) 1, IsScSmooth (E := Z.prod ((BJ).sp 2 le_rfl).shift) (F := ((BJ).sp 2 le_rfl).shift) (U ×ˢ univ) T ∧
      ∀ p ∈ U, ∀ ξ, ∀ y ∉ W.pts, (BJ).ev le_rfl 1 y (T (p, ξ)) = c (𝓕.w p y) ∘L (BJ).ev le_rfl 1 y ξ := by
  classical
  -- the coefficient off the discs
  obtain ⟨S, hS, hS'⟩ := exists_superpose_open (P := P) (F := V) (G := F →L[ℝ] F) W (Nat.le_succ 2) 𝓕.contMDiff_coreCut 𝓕.disjoint_tsupport_coreCut
    (Ω := univ) isOpen_univ (g := fun q => q.2.1 • c q.2.2) (contDiff_snd.fst.smul (hc.comp contDiff_snd.snd)).contDiffOn fun _ _ => zero_smul _ _
  have hu : W.valSet (P := P) (F := V) (Nat.le_succ 2) 𝓕.coreCut univ = univ := eq_univ_of_forall fun _ _ _ => mem_univ _
  rw [hu] at hS hS'
  let A : Z 0 → (W.sp (F →L[ℝ] F) 3 (Nat.le_succ 2)) 0 := fun p => S (𝓕.par p, 𝓕.core p)
  have hA : IsScSmooth (E := Z) (F := W.sp (F →L[ℝ] F) 3 (Nat.le_succ 2)) U A :=
    IsScSmooth.comp hU.isScDomain (isScDomain_univ _) hS
      (IsScSmooth.scPair hU.isScDomain (F := ScBanach.const P) 𝓕.par_smooth 𝓕.core_smooth) (mapsTo_univ _ _)
  have hA' : ∀ p ∈ U, ∀ y ∉ W.pts, linPart J₀ (W.ev _ (Nat.le_succ 2) 0 y (A p)) = 𝓕.coreCut y • c (𝓕.w p y) := fun p hp y hy => by
    rw [hS' (𝓕.par p) (𝓕.core p) (mem_univ _) y, map_smul, linPart_eq hJ (hcJ _)]
    by_cases h : 𝓕.coreCut y = 0
    · rw [h, zero_smul, zero_smul]
    · rw [𝓕.w_eq_core hp hy h]
  have hsum : ∀ (y : X.S) (G : E2 →L[ℝ] F), 𝓕.coreCut y • G + ∑ x ∈ W.finite_pts.toFinset, surfCut neckCut (𝓕.φ x) y • G = G := fun y G => by
    rw [← Finset.sum_smul, ← add_smul, coreCut, sub_add_cancel, one_smul]
  obtain ⟨⟨B₀, hB₀, hB₀'⟩, ⟨B₁, hB₁, hB₁'⟩⟩ := W.exists_bilinSc hJ
  have hE := fun x : W.pts => (𝓕.ends x.1 x.2).exists_mul hJ (𝓕.disk x.1 x.2) x.2 hU 𝓕.par_smooth hc hcJ
  constructor
  · choose T hT hT' using fun x => (hE x).1
    have hd := (hU.prod_univ ((BJ).sp 2 le_rfl)).isScDomain
    have h1 := (fstSc Z ((BJ).sp 2 le_rfl)).isScSmooth hd
    have h2 := (sndSc Z ((BJ).sp 2 le_rfl)).isScSmooth hd
    refine ⟨fun z => B₀ (A z.1, z.2) + ∑ x ∈ W.finite_pts.toFinset, if hx : x ∈ W.pts then T ⟨x, hx⟩ z else 0, ?_, fun p hp ξ y hy => ?_⟩
    · refine IsScSmooth.add hd (IsScSmooth.comp hd (isScDomain_univ _) hB₀ (IsScSmooth.scPair hd (IsScSmooth.comp hd hU.isScDomain hA h1 fun z hz => hz.1) h2)
        (mapsTo_univ _ _)) (IsScSmooth.finsetSum hd _ fun x hx => ?_)
      simp only [dif_pos (W.finite_pts.mem_toFinset.1 hx)]
      exact hT _
    · rw [map_add, map_sum, hB₀', hA' p hp y hy]
      refine Eq.trans ?_ (hsum y (c (𝓕.w p y) ∘L (BJ).ev le_rfl 0 y ξ))
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun x hx => ?_)
      rw [dif_pos (W.finite_pts.mem_toFinset.1 hx), hT' _ p hp ξ y hy]
  · choose T hT hT' using fun x => (hE x).2
    have hd := (hU.prod_univ ((BJ).sp 2 le_rfl).shift).isScDomain
    have h1 := (fstSc Z ((BJ).sp 2 le_rfl).shift).isScSmooth hd
    have h2 := (sndSc Z ((BJ).sp 2 le_rfl).shift).isScSmooth hd
    refine ⟨fun z => B₁ (A z.1, z.2) + ∑ x ∈ W.finite_pts.toFinset, if hx : x ∈ W.pts then T ⟨x, hx⟩ z else 0, ?_, fun p hp ξ y hy => ?_⟩
    · refine IsScSmooth.add (F := ((BJ).sp 2 le_rfl).shift) hd (IsScSmooth.comp hd (isScDomain_univ _) hB₁ (IsScSmooth.scPair hd (IsScSmooth.comp hd hU.isScDomain hA h1 fun z hz => hz.1) h2)
        (mapsTo_univ _ _)) (IsScSmooth.finsetSum hd _ fun x hx => ?_)
      simp only [dif_pos (W.finite_pts.mem_toFinset.1 hx)]
      exact hT _
    · rw [map_add, map_sum, hB₁', hA' p hp y hy]
      refine Eq.trans ?_ (hsum y (c (𝓕.w p y) ∘L (BJ).ev le_rfl 1 y ξ))
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun x hx => ?_)
      rw [dif_pos (W.finite_pts.mem_toFinset.1 hx), hT' _ p hp ξ y hy]

variable (hU : IsRelOpenInQuadrant Z D U)
include hU

/-- **The map `(p, ξ) ↦ c(w_p) ξ`.** -/
def mulFam : Z 0 × ((BJ).sp 2 le_rfl) 0 → ((BJ).sp 2 le_rfl) 0 := (𝓕.exists_mul hJ hc hcJ hU).1.choose

/-- Its values. -/
theorem ev_mulFam {p : Z 0} (hp : p ∈ U) (ξ : ((BJ).sp 2 le_rfl) 0) {y : X.S} (hy : y ∉ W.pts) :
    (BJ).ev le_rfl 0 y (𝓕.mulFam hJ hc hcJ hU (p, ξ)) = c (𝓕.w p y) ∘L (BJ).ev le_rfl 0 y ξ := (𝓕.exists_mul hJ hc hcJ hU).1.choose_spec.2 p hp ξ y hy

/-- **It is sc-smooth.** -/
theorem isScSmooth_mulFam : IsScSmooth (E := Z.prod ((BJ).sp 2 le_rfl)) (F := (BJ).sp 2 le_rfl) (U ×ˢ univ) (𝓕.mulFam hJ hc hcJ hU) :=
  (𝓕.exists_mul hJ hc hcJ hU).1.choose_spec.1

/-- **It is sc-smooth for the second filtration**: over `p` of level `m` it maps the forms of level `m + 1` to forms of level `m + 1`. -/
theorem isScSmooth_mulFam_shift : ∃ T : Z 0 × ((BJ).sp 2 le_rfl) 1 → ((BJ).sp 2 le_rfl) 1,
    IsScSmooth (E := Z.prod ((BJ).sp 2 le_rfl).shift) (F := ((BJ).sp 2 le_rfl).shift) (U ×ˢ univ) T ∧
      ∀ p ∈ U, ∀ ξ, ((BJ).sp 2 le_rfl).toBase 1 (T (p, ξ)) = 𝓕.mulFam hJ hc hcJ hU (p, ((BJ).sp 2 le_rfl).toBase 1 ξ) := by
  obtain ⟨T, hT, hT'⟩ := (𝓕.exists_mul hJ hc hcJ hU).2
  refine ⟨T, hT, fun p hp ξ => (BJ).ev_inj fun y => ?_⟩
  rw [(BJ).ev_base]
  by_cases hy : y ∈ W.pts
  · rw [((BJ).ev_mem_forms _).1.zero y hy, ((BJ).ev_mem_forms _).1.zero y hy]
  · rw [𝓕.ev_mulFam hJ hc hcJ hU hp _ hy, hT' p hp ξ y hy, (BJ).ev_base]

/-- It is linear in `ξ`. -/
theorem isLinearMap_mulFam {p : Z 0} (hp : p ∈ U) : IsLinearMap ℝ fun ξ => 𝓕.mulFam hJ hc hcJ hU (p, ξ) where
  map_add ξ ξ' := ev_ext hJ fun y hy => by
    simp only [map_add, 𝓕.ev_mulFam hJ hc hcJ hU hp _ hy, ContinuousLinearMap.comp_add]
  map_smul r ξ := ev_ext hJ fun y hy => by
    simp only [map_smul, 𝓕.ev_mulFam hJ hc hcJ hU hp _ hy, ContinuousLinearMap.comp_smul]

/-- **The double filtration is preserved**: for `p` of level `m` and `k ≤ m + 1` the forms of level `k` are mapped to forms of level `k`. -/
theorem mulFam_mem {m k : ℕ} (hk : k ≤ m + 1) {p : Z 0} (hp : p ∈ U) (hpm : p ∈ range (Z.toBase m)) {ξ : ((BJ).sp 2 le_rfl) 0}
    (hξ : ξ ∈ range (((BJ).sp 2 le_rfl).toBase k)) : 𝓕.mulFam hJ hc hcJ hU (p, ξ) ∈ range (((BJ).sp 2 le_rfl).toBase k) := by
  set G := (BJ).sp 2 le_rfl
  obtain _ | k := k
  · exact ⟨_, rfl⟩
  obtain ⟨T, hT, hT'⟩ := 𝓕.isScSmooth_mulFam_shift hJ hc hcJ hU
  have hle : ∀ j i, i ≤ j → range (Z.toBase j) ≤ range (Z.toBase i) := fun j i hij => by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (Z.range_toBase_succ_le j).trans ih
  obtain ⟨p', rfl⟩ := hle m k (by omega) hpm
  obtain ⟨ξ', rfl⟩ := hξ
  obtain ⟨ζ, hζ⟩ := hT.isSc1.isSc0.mem_range k (p', ξ') ⟨by rw [ScBanach.prod_toBase]; exact hp, mem_univ _⟩
  refine ⟨ζ, ?_⟩
  calc G.toBase (k + 1) ζ = G.toBase 1 (G.shift.toBase k ζ) := G.shift_toBase k ζ
    _ = G.toBase 1 (T (Z.toBase k p', G.shift.toBase k ξ')) := congrArg _ (hζ.trans (congrArg T (ScBanach.prod_toBase Z G.shift k (p', ξ'))))
    _ = 𝓕.mulFam hJ hc hcJ hU (Z.toBase k p', G.toBase 1 (G.shift.toBase k ξ')) := hT' _ hp _
    _ = _ := by rw [G.shift_toBase k ξ']

end MapFamily

end Surface

end EndSystem

end Family

end SFT
