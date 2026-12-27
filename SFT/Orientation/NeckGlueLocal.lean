import SFT.Orientation.NeckForms
import SFT.Orientation.LocalGlue

/-!
# The gluing maps of a surface with necks are local near the free ends

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Bourgeois–Mohnke, *Coherent orientations in symplectic field theory*; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §10.1, §15 and §18.3.

`X'` is a surface with necks, obtained from `X` (`NeckSurf`). `b(y, k)` are the values of the constants `k = (k_i)` of the necks, multiplied by cut-off functions: near the punctures of the pairs `b(y, k)` is `Λ(y) k_i(t)`. The value of `(k, h)` at `y ∈ X` is `h(y) + b(y, k)`. Let `O ⊂ X` be an open set which does not meet the necks, and on
which the constants vanish. Then the gluing maps of the sections and of the forms are local on `O`.

* `NeckSurf.GlueS`, `NeckSurf.GlueF`: the values of the two gluing maps; `NeckSurf.exists_glueS`, `NeckSurf.exists_glueF'`: such maps exist.
* `NeckSurf.CstFields`: the constants as sections; `NeckSurf.cst_eq_zero`: a section does not have a constant as its limit.
* **`NeckSurf.GlueS.localS`**, **`NeckSurf.GlueF.localF`**: they are local on `O`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev SFT.Fredholm

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

namespace NeckSurf

variable {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {B' : W'.EndBundle F}
  {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : X'.S → F →L[ℝ] E2 →L[ℝ] F} {a : SurfLoc B B' A A'} {𝒩 : Type} {V : 𝒩 → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
  {Φ : Bool → ∀ i, B.Frame (V i) A} {J : ∀ i, ComplexStr (V i)} {R : 𝒩 → ℝ} (N : NeckSurf a Φ J R) {i : 𝒩} {ℓ m : ℕ} {δ : 𝒩 → ℝ} (hδ : ∀ i, 0 ≤ δ i)
  (hB : B.IsMatched) (hB' : B'.IsMatched) (hℓ : 2 ≤ ℓ) (eδ : ∀ b i, W.w m (Φ b i).x = δ i) {S : ∀ i, SmLoop (V i)} [∀ i, FiniteDimensional ℝ (kerLoops (J i) (S i).1)] [Fintype 𝒩]
  {ρ θ : ℝ → ℝ} (hM : NeckMatrix ρ θ) (lam : ∀ i, Mdl.Sp (V i) (ℓ + m + 1) (hδ i) →L[ℝ] kerLoops (J i) (S i).1) {μ : 𝒩 → (ℝ → ℝ) → ℝ}

/-! ## 1. The values of the gluing maps -/

/-- **The gluing map of the sections**, by its values, see `exists_S`. -/
structure GlueS (β : Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (T : (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ≃L[ℝ] ((sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Anti J S (ℓ + m + 1) hδ) : Prop where
  core : ∀ x, ∀ y ∈ a.τ.source, sev hB' (hℓ.trans (Nat.le_succ ℓ)) m y (T x).1 = sev hB (hℓ.trans (Nat.le_succ ℓ)) m (a.τ y) (x.2 + β x.1)
  neck : ∀ x i q, |q.1| < 6 → sev hB' (hℓ.trans (Nat.le_succ ℓ)) m (N.pt i q) (T x).1 = N.Λ i (N.pt i q) (Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (N.nt hδ hB hℓ eδ hM lam i x).1.1 q)
  anti : ∀ x i, (T x).2 i = (N.nt hδ hB hℓ eδ hM lam i x).2

/-- **The gluing map of the forms**, by its values, see `exists_Γ`. -/
structure GlueF (T : ((B.sp ℓ hℓ) m) ≃L[ℝ] ((B'.sp ℓ hℓ) m) × AntiF V (ℓ + m) hδ) : Prop where
  core : ∀ x, ∀ y ∈ a.τ.source, B'.ev hℓ m y (T x).1 = B.ev hℓ m (a.τ y) x ∘L a.D y
  neck : ∀ x i q, |q.1| < 6 → (2 : ℝ) • B'.ev hℓ m (N.pt i q) (T x).1 (N.vs i (N.pt i q)) = N.Λ i (N.pt i q) (Mdl.val (show 2 ≤ ℓ + m by omega) (N.ntF hδ hℓ eδ hM i x).1 q)
  anti : ∀ x i, (T x).2 i = (N.ntF hδ hℓ eδ hM i x).2

/-- **The constants as sections with cut-off functions.** `b(y, k)` is the value of the constants `k` at `y`; `β k` is the section which is equal to `b(·, k)` where `τ⁻¹` is defined. -/
structure CstFields (S : ∀ i, SmLoop (V i)) (β : Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (b : X.S → Csts J S →ₗ[ℝ] F) : Prop where
  eq : ∀ y ∈ a.τ.target, ∀ k, sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (β k) = b y k
  end_eq : ∀ k c i q, R i - 6 < (pos c (R i) q).1 → b (N.ed c i q) k = (Φ c i).Λ (N.ed c i q) ((k i).1 (q.2 : S¹))

variable {hδ hB hB' hℓ eδ hM lam} {β : Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} {b : X.S → Csts J S →ₗ[ℝ] F}

variable {N}

lemma ed_target {c : Bool} {q : ℝ × ℝ} (h1 : R i - 6 < (pos c (R i) q).1) (h2 : (pos c (R i) q).1 < R i - 1) : N.ed c i q ∈ a.τ.target := by
  obtain ⟨c0, c1, -⟩ := N.core c i q h1 h2
  have := a.τ.map_source c0
  rwa [show a.τ _ = N.ed c i q from c1] at this

theorem CstFields.isCst (hb : N.CstFields hB hℓ S β b) : N.IsCst hB hℓ β := fun k c i q h1 h2 => by rw [hb.eq _ (ed_target h1 h2), hb.end_eq k c i q h1]

variable (N) in
/-- **A section does not have a constant as its limit** at a puncture. -/
theorem cst_eq_zero {h : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} (c : Bool) (i : 𝒩) (k : kerLoops (J i) (S i).1) (e : ∀ q, R i - 6 < (pos c (R i) q).1 → sev hB (hℓ.trans (Nat.le_succ ℓ)) m (N.ed c i q) h + (Φ c i).Λ (N.ed c i q) (k.1 (q.2 : S¹)) = 0) : k = 0 := by
  have hx : (Φ c i).x ∈ W.pts := Or.inl (N.x_mem c i)
  refine Subtype.ext (ContinuousMap.ext fun t => ?_)
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
  obtain ⟨g, s₀, hg, -, hg2⟩ := (Φ c i).bdd' hx
  obtain ⟨C, -, hC'⟩ := hg.bound 0
  have hC : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ‖g p‖ ≤ C := fun p hp => by simpa using hC' p hp
  have hh := (mem_maps.1 (sev_mem hB h).1)
  let t' : ℝ := bif c then t else -t
  have h1 : Tendsto (fun s : ℝ => sev hB (hℓ.trans (Nat.le_succ ℓ)) m (X.polar (Φ c i).φ (s, t')) h) atTop (𝓝 0) := by
    have := (hh.1.tendsto (Φ c i).x).comp ((Φ c i).hφ.tendsto_polar t')
    rwa [hh.2.1 _ (N.x_mem c i)] at this
  have h2 : Tendsto (fun s : ℝ => C * ‖sev hB (hℓ.trans (Nat.le_succ ℓ)) m (X.polar (Φ c i).φ (s, t')) h‖) atTop (𝓝 0) := by simpa using h1.norm.const_mul C
  refine norm_le_zero_iff.1 (ge_of_tendsto h2 ?_)
  filter_upwards [eventually_gt_atTop (R i - 6), eventually_ge_atTop s₀] with s h3 h4
  obtain ⟨q, hq⟩ := pos_surj c (R i) (s, t')
  have hq1 : R i - 6 < (pos c (R i) q).1 := by rw [hq]; exact h3
  have hq2 : q.2 = t := by
    have := congrArg Prod.snd hq
    cases c
    · exact neg_injective this
    · exact this
  have e1 := e q hq1
  have e2 : k.1 (t : S¹) = -(Φ c i).Λ' (N.ed c i q) (sev hB (hℓ.trans (Nat.le_succ ℓ)) m (N.ed c i q) h) := by
    rw [eq_neg_of_add_eq_zero_left e1, map_neg, neg_neg, N.frame_inv hq1, hq2]
  have e3 : N.ed c i q = X.polar (Φ c i).φ (s, t') := by rw [ed, hq]
  change ‖k.1 (t : S¹)‖ ≤ _
  rw [e2, norm_neg, e3, show (Φ c i).Λ' (X.polar (Φ c i).φ (s, t')) = g (s, t') from hg2 (s, t') h4]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hC _ h4) (norm_nonneg _))

/-! ## 2. The sections -/

variable (hR : ∀ i, 7 ≤ R i) (hl : ∀ i, IsAverage (b := Mdl.bas (V i)) (S i).2.2 (lam i) (μ i))

include hR hl in
variable (hδ hB hB' hℓ eδ hM lam) in
/-- **The gluing map of the sections exists.** -/
theorem exists_glueS (hb : N.CstFields hB hℓ S β b) : ∃ T, N.GlueS hδ hB hB' hℓ eδ hM lam β T :=
  let ⟨T, h1, h2, h3⟩ := N.exists_S hδ hB hB' hℓ eδ hM hl hb.isCst hR; ⟨T, h1, h2, h3⟩

variable (B' hδ hℓ eδ hM) (N) in
/-- **The gluing map of the forms exists.** -/
theorem exists_glueF' : ∃ T, N.GlueF (B' := B') hδ hℓ eδ hM T := let ⟨T, h1, h2, h3⟩ := N.exists_Γ hδ hℓ eδ hM; ⟨T, h1, h2, h3⟩

variable (hB hℓ b) in
/-- The value `h(y) + b(y, k)`. -/
def evC (y : X.S) : (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) →ₗ[ℝ] F := valS m hB hℓ y ∘ₗ LinearMap.snd ℝ _ _ + b y ∘ₗ LinearMap.fst ℝ _ _

lemma evC_apply (y : X.S) (x : Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) : evC hB hℓ b y x = sev hB (hℓ.trans (Nat.le_succ ℓ)) m y x.2 + b y x.1 := rfl

variable {O : Set X.S} (hO : IsOpen O) (hO1 : ∀ c i, Disjoint (cap (Φ c i) (R i - 6)) O)

include hO1 in
lemma ed_notMem_O {c : Bool} {q : ℝ × ℝ} (h1 : R i - 6 < (pos c (R i) q).1) : N.ed c i q ∉ (a.shr hO).τ.target := fun h => disjoint_left.1 (hO1 c i) ((ed_mem_cap h1).2 h1) h.1

include hO1 in
/-- If `h + b(·, k)` vanishes off `O`, then `k = 0`, and `h` vanishes near the punctures of the pairs. -/
theorem CstFields.eq_zero (hb : N.CstFields hB hℓ S β b) {x : Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} (hx : ∀ y ∉ (a.shr hO).τ.target, y ∉ W.pts → evC hB hℓ b y x = 0) :
    x.1 = 0 ∧ ∀ c i q, R i - 6 < (pos c (R i) q).1 → sev hB (hℓ.trans (Nat.le_succ ℓ)) m (N.ed c i q) x.2 = 0 := by
  have h1 : ∀ c i q, R i - 6 < (pos c (R i) q).1 → sev hB (hℓ.trans (Nat.le_succ ℓ)) m (N.ed c i q) x.2 + (Φ c i).Λ (N.ed c i q) ((x.1 i).1 (q.2 : S¹)) = 0 := fun c i q hq => by
    have := hx (N.ed c i q) (ed_notMem_O hO hO1 hq) (ed_notMem hq)
    rwa [evC_apply, hb.end_eq _ c i q hq] at this
  have h2 : x.1 = 0 := funext fun i => N.cst_eq_zero (hB := hB) (hℓ := hℓ) (h := x.2) true i (x.1 i) (h1 true i)
  refine ⟨h2, fun c i q hq => ?_⟩
  have := h1 c i q hq
  rw [h2] at this
  exact (add_zero _).symm.trans (Eq.trans (congrArg (_ + ·) (map_zero _).symm) this)

include hO1 hR hl in
/-- **The gluing map of the sections is local** on `O`. -/
theorem GlueS.localS {T : (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ≃L[ℝ] ((sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Anti J S (ℓ + m + 1) hδ} (hT : N.GlueS hδ hB hB' hℓ eδ hM lam β T) (hb : N.CstFields hB hℓ S β b) (hO2 : ∀ y ∈ O, ∀ k, b y k = 0) :
    LocalS (a.shr hO) hℓ T (evC hB hℓ b) := by
  have hk : 2 ≤ ℓ + m + 1 := by omega
  have key : ∀ x : Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m, (∀ y ∉ (a.shr hO).τ.target, y ∉ W.pts → evC hB hℓ b y x = 0) → ∀ c i q, R i - 6 < (pos c (R i) q).1 → Mdl.val hk (cmp c (SFT.Orientation.B _ _ (hδ i) (R i) (N.ny hδ hB hℓ eδ i x.2))) q = 0 := fun x hx c i q hq => by
    rw [N.val_ny hδ hB hℓ eδ c i x.2 hq, (hb.eq_zero hO hO1 hx).2 c i q hq, map_zero]
  have z : ∀ i (q : ℝ × ℝ), Mdl.val hk (0 : Mdl.Sp (V i) (ℓ + m + 1) (hδ i)) q = 0 := fun i q => map_zero (Mdl.valL hk q)
  have key1 : ∀ x : Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m, (∀ y ∉ (a.shr hO).τ.target, y ∉ W.pts → evC hB hℓ b y x = 0) → ∀ i (p : ℝ × ℝ), -3 < p.1 → Mdl.val hk (SFT.Orientation.B _ _ (hδ i) (R i) (N.nx hδ hB hℓ eδ i x).1).1 p = Mdl.val hk (SFT.Orientation.B _ _ (hδ i) (R i) (0 : P (finrank ℝ (V i)) (ℓ + m + 1) (hδ i) × (kerLoops (J i) (S i).1 × PUnit.{1})).1).1 p := fun x hx i p hp => by
    refine (key x hx true i p ((pos_bd'.1 rfl).2 (by linarith))).trans ?_
    rw [Prod.fst_zero, map_zero]; exact (z i p).symm
  have key2 : ∀ x : Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m, (∀ y ∉ (a.shr hO).τ.target, y ∉ W.pts → evC hB hℓ b y x = 0) → ∀ i (p : ℝ × ℝ), p.1 < 3 → Mdl.val hk (SFT.Orientation.B _ _ (hδ i) (R i) (N.nx hδ hB hℓ eδ i x).1).2 p = Mdl.val hk (SFT.Orientation.B _ _ (hδ i) (R i) (0 : P (finrank ℝ (V i)) (ℓ + m + 1) (hδ i) × (kerLoops (J i) (S i).1 × PUnit.{1})).1).2 p := fun x hx i p hp => by
    refine (key x hx false i p ((pos_bd'.2 rfl).2 (by linarith))).trans ?_
    rw [Prod.fst_zero, map_zero]; exact (z i p).symm
  refine ⟨⟨fun y hy hW x => ?_, fun x hx => funext fun i => ?_, fun x hx y hy hW => ?_⟩, fun y hy hW x => ?_, fun y hW h => ?_⟩
  · change sev hB' _ m (a.τ.symm y) (T x).1 = _
    rw [hT.core x _ (a.τ.map_target hy.2), a.τ.right_inv hy.2, map_add, hb.eq y hy.2]; rfl
  · change (T x).2 i = 0
    rw [hT.anti, nt, ContinuousLinearMap.comp_apply, totL_snd_congr hk hM (hl i) (R := R i) (x := N.nx hδ hB hℓ eδ i x) (x' := 0) (key1 x hx i) (key2 x hx i), map_zero]; rfl
  · change sev hB' _ m y (T x).1 = 0
    by_cases h1 : y ∈ a.τ.source
    · have h2 : a.τ y ∉ (a.shr hO).τ.target := fun h => hy ⟨a.τ y, h, a.τ.left_inv h1⟩
      have h3 := hx _ h2 fun h => hW ((a.pts y h1).2 h)
      rw [hT.core x y h1, map_add, hb.eq _ (a.τ.map_source h1)]; exact h3
    · obtain ⟨i, hi⟩ := N.cover y h1
      obtain ⟨q, hq, rfl⟩ := exists_pt hi
      have hq1 : |q.1| < 3 := by
        by_contra hc
        rcases le_abs.1 (not_lt.1 hc) with h | h
        · exact h1 (N.core false i q (lt_pos hq false) ((pos_bd.2 rfl).2 (by linarith))).1
        · exact h1 (N.core true i q (lt_pos hq true) ((pos_bd.1 rfl).2 (by linarith))).1
      have h0 : (N.nx hδ hB hℓ eδ i x).2.1 = 0 := congrFun (hb.eq_zero hO hO1 hx).1 i
      rw [hT.neck x i q hq, nt, ContinuousLinearMap.comp_apply, totL_fst_congr hk hM (hl i) (R := R i) (x := N.nx hδ hB hℓ eδ i x) (x' := 0) h0 (key1 x hx i) (key2 x hx i) hq1, map_zero]
      exact (congrArg _ (z i q)).trans (map_zero _)
  · change sev hB _ m y x.2 + b y x.1 = sev hB _ m y x.2
    rw [hO2 y hy.1, add_zero]
  · change sev hB _ m y h + b y 0 = _
    rw [map_zero, add_zero]; rfl

/-! ## 3. The forms -/

include hO1 hR in
/-- **The gluing map of the forms is local** on `O`. -/
theorem GlueF.localF {T : ((B.sp ℓ hℓ) m) ≃L[ℝ] ((B'.sp ℓ hℓ) m) × AntiF V (ℓ + m) hδ} (hT : N.GlueF hδ hℓ eδ hM T) : LocalF (a.shr hO) hℓ T := by
  have hk : 2 ≤ ℓ + m := by omega
  have key : ∀ x : (B.sp ℓ hℓ) m, (∀ y ∉ (a.shr hO).τ.target, y ∉ W.pts → valF B m hℓ y x = 0) → ∀ c i q, R i - 6 < (pos c (R i) q).1 → Mdl.val hk (cmp c (SFT.Orientation.B _ _ (hδ i) (R i) (N.nz hδ hℓ eδ i x))) q = 0 := fun x hx c i q hq => by
    have h1 : B.ev hℓ m (N.ed c i q) x = 0 := hx (N.ed c i q) (ed_notMem_O hO hO1 hq) (ed_notMem hq)
    rw [N.val_nz hδ hℓ eδ c i x hq, h1]
    change _ • _ • (Φ c i).Λ' _ (0 : F) = 0
    rw [map_zero, smul_zero, smul_zero]
  refine ⟨fun y hy hW x => ?_, fun x hx => funext fun i => ?_, fun x hx y hy hW => ?_⟩
  · refine ContinuousLinearMap.ext fun v => ?_
    have h1 := hT.core x _ (a.τ.map_target hy.2)
    rw [a.τ.right_inv hy.2] at h1
    have h2 := DomLoc.D_symm (t := (BunLoc.ofSurf a).toDomLoc) hy.2 v
    exact (congrArg (fun L : E2 →L[ℝ] F => L ((BunLoc.ofSurf a).toDomLoc.symm.D y v)) h1).trans (congrArg (B.ev hℓ m y x) h2)
  · change (T x).2 i = 0
    rw [hT.anti]
    refine Mdl.val_injective hk fun p => ?_
    change Mdl.val hk (mulM _ _ _ hM (SFT.Orientation.B _ _ (hδ i) (R i) (N.nz hδ hℓ eδ i x))).2 p = _
    rw [(val_mulM hk hM _ p).2, map_zero (Mdl.valL hk p) |> fun h : Mdl.val hk 0 p = 0 => h]
    have e1 : mC ρ θ 1 p.1 • Mdl.val hk (SFT.Orientation.B _ _ (hδ i) (R i) (N.nz hδ hℓ eδ i x)).2 p = 0 := by
      by_cases hp : p.1 < 6
      · rw [show Mdl.val hk (SFT.Orientation.B _ _ (hδ i) (R i) (N.nz hδ hℓ eδ i x)).2 p = 0 from key x hx false i p ((pos_bd'.2 rfl).2 hp), smul_zero]
      · rw [fc_right hM (by linarith), zero_smul]
    have e2 : mS ρ θ 1 p.1 • Mdl.val hk (SFT.Orientation.B _ _ (hδ i) (R i) (N.nz hδ hℓ eδ i x)).1 p = 0 := by
      by_cases hp : -6 < p.1
      · rw [show Mdl.val hk (SFT.Orientation.B _ _ (hδ i) (R i) (N.nz hδ hℓ eδ i x)).1 p = 0 from key x hx true i p ((pos_bd'.1 rfl).2 hp), smul_zero]
      · rw [fs_left hM (by linarith), zero_smul]
    rw [e1, e2, sub_zero]
  · change B'.ev hℓ m y (T x).1 = 0
    by_cases h1 : y ∈ a.τ.source
    · have h2 : a.τ y ∉ (a.shr hO).τ.target := fun h => hy ⟨a.τ y, h, a.τ.left_inv h1⟩
      have h3 : B.ev hℓ m (a.τ y) x = 0 := hx _ h2 fun h => hW ((a.pts y h1).2 h)
      rw [hT.core x y h1, h3, ContinuousLinearMap.zero_comp]
    · obtain ⟨i, hi⟩ := N.cover y h1
      refine ext_vs hi ((B'.ev_mem_forms _).1.anti y hW) (T' := 0) (fun v => by simp) ?_
      obtain ⟨q, hq, rfl⟩ := exists_pt hi
      refine smul_right_injective F (two_ne_zero (α := ℝ)) ((hT.neck x i q hq).trans ?_)
      change N.Λ i _ (Mdl.val hk (mulM _ _ _ hM (SFT.Orientation.B _ _ (hδ i) (R i) (N.nz hδ hℓ eδ i x))).1 q) = (2 : ℝ) • (0 : F)
      rw [(val_mulM hk hM _ q).1, show Mdl.val hk (SFT.Orientation.B _ _ (hδ i) (R i) (N.nz hδ hℓ eδ i x)).1 q = 0 from key x hx true i q (lt_pos hq true), show Mdl.val hk (SFT.Orientation.B _ _ (hδ i) (R i) (N.nz hδ hℓ eδ i x)).2 q = 0 from key x hx false i q (lt_pos hq false),
        smul_zero, smul_zero, add_zero, map_zero, smul_zero]

end NeckSurf

end SFT.Orientation
