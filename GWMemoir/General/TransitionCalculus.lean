import GWMemoir.General.FilledCRSectionCalculus
import GWMemoir.General.FilledCRSectionInputs
import GWMemoir.Comp51
import GWMemoir.Reparam255
import GWMemoir.Wide257Mult

/-!
# Composition with families of maps in the sc-calculus on the cylinder

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 2.55, 2.57, 5.1 and the
proof of Theorem 3.13 (Lemma 3.17).  The class `IsScCyl` of sc-smooth families of functions on the
cylinder is closed under the composition with maps depending on the parameter:

* **`IsScCyl.reparam`**: `b(θ(x), p) F(x)(Ψ(θ(x), p))` for a family `Ψ` of embeddings of a compact subset
  of the open strip, `b` carried by it (Theorem 2.55);
* **`IsScCyl.compCyl`**: `F(x) ∘ Ψ(θ(x), ·)` for a family of maps of the whole cylinder (Theorem 5.1);
* `IsScCyl.shift`, **`IsScCyl.wideY`**: `χ(s - R/2) F(R - s, ϑ - t)` for `χ` with arbitrary compact support;
* **`IsScCyl.subst₃`**: `Φ(c(x) + F(x)) G(x)` in class `3`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck GWMemoir.Reparam255 GWMemoir.Comp51

noncomputable section

namespace GWMemoir.General

variable {V V' W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {X : ScBanach} {k : ℕ} {U : Set (X 0)}
  {F G : X 0 → ℝ × ℝ → V}

/-! ## 1. Families of operators in a finite-dimensional parameter -/

namespace IsScCyl

/-- The image under a family of operators in a finite-dimensional parameter, given its action on the
values. -/
lemma famP (hU : IsScDomain X U) {k' : ℕ} (hF : IsScCyl δ h0 hmono k U F) {P : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {B : Set P} (hB : IsOpen B) {θ : X 0 → P}
    (hθ : IsScSmooth (F := ScBanach.const P) U θ) (hθB : ∀ x ∈ U, θ x ∈ B)
    {T : P → ScOperator (Zs δ h0 hmono k) (Zs δ h0 hmono k')}
    (hT : ∀ n, IsScFam n P _ _ B T) {F' : X 0 → ℝ × ℝ → V'} (L : (V' →L[ℝ] ℝ) → V →L[ℝ] ℝ)
    (hv : ∀ x ∈ U, ∀ (ℓ : V' →L[ℝ] ℝ) (v : (Zs δ h0 hmono k) 0),
      HasVal δ h0 hmono v (fun p => L ℓ (F x p)) →
        HasVal δ h0 hmono (T (θ x) 0 v) fun p => ℓ (F' x p)) :
    IsScCyl δ h0 hmono k' U F' := fun ℓ => by
  obtain ⟨r, hr, hrv⟩ := hF (L ℓ)
  have h1 : IsScSmooth (F := (ScBanach.const P).prod (Zs δ h0 hmono k)) U
      (fun x => ((θ x, r x) : ((ScBanach.const P).prod (Zs δ h0 hmono k)) 0)) :=
    IsScSmooth.scPair hU hθ hr
  have h2 : IsScSmooth (famDom (Zs δ h0 hmono k) B) (famMap T) := fun n => (hT n).isSck hB
  exact ⟨fun x => T (θ x) 0 (r x), IsScSmooth.comp hU (isScDomain_famDom hB) h2 h1
    fun x hx => hθB x hx, fun x hx => hv x hx ℓ _ (hrv x hx)⟩

/-- Restriction to a smaller domain. -/
lemma restrict {U' : Set (X 0)} (hU' : IsScDomain X U') (hF : IsScCyl δ h0 hmono k U F)
    (h : U' ⊆ U) : IsScCyl δ h0 hmono k U' F :=
  hF.mono hU' h fun hr => IsScSmooth.of_subset hU' h hr

/-- The composition with a sc-smooth map. -/
lemma compMap {Y : ScBanach} {U' : Set (Y 0)} (hU : IsScDomain X U) (hU' : IsScDomain Y U')
    (hF : IsScCyl δ h0 hmono k U F) {g : Y 0 → X 0} (hg : IsScSmooth U' g) (hm : MapsTo g U' U) :
    IsScCyl δ h0 hmono k U' fun y => F (g y) := fun ℓ => by
  obtain ⟨r, hr, hv⟩ := hF ℓ
  exact ⟨fun y => r (g y), IsScSmooth.comp hU' hU hr hg hm, fun y hy => hv _ (hm hy)⟩

/-! ## 2. Compositions -/

section Compositions

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {B : Set P}
  {θ : X 0 → P}

/-- **Composition with a family of embeddings, with a cut-off** (Theorem 2.55). -/
theorem reparam (hU : IsScDomain X U) (hF : IsScCyl δ h0 hmono k U F)
    (hθ : IsScSmooth (F := ScBanach.const P) U θ) (hθB : ∀ x ∈ U, θ x ∈ B)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : K ⊆ openStrip) {b : P × (ℝ × ℝ) → ℝ}
    {Ψ : P × (ℝ × ℝ) → ℝ × ℝ} (h : rp255_Hyp K B b Ψ) :
    IsScCyl δ h0 hmono k U fun x p => b (θ x, p) • F x (Ψ (θ x, p)) := by
  refine hF.famP hU h.isOpen hθ hθB (fun n => rp255_isScFam hK hKs k δ h0 hmono n h) (fun ℓ => ℓ)
    fun x hx ℓ v hv => ?_
  have hp := hθB x hx
  have hok : rp255_Ok (K := K) (fun p => b (θ x, p)) (fun p => Ψ (θ x, p)) := h.ok hK hp
  have e1 := rp255_coeFn_opH hK hKs hok (δ_nonneg δ h0 hmono 0) (δ_nonneg δ h0 hmono 0) v
  have e2 := ChartChange.comp_congr (D := rp255_cc hK hKs hok.2) hok.1.2 hv
  filter_upwards [e1, e2] with p h1 h2
  rw [map_smul, smul_eq_mul]
  exact h1.trans h2

/-- **Composition with a family of maps of the whole cylinder** (Theorem 5.1). -/
theorem compCyl (hU : IsScDomain X U) (hF : IsScCyl δ h0 hmono k U F)
    (hper : ∀ x ∈ U, ∀ s t, F x (s, t + 1) = F x (s, t))
    (hθ : IsScSmooth (F := ScBanach.const P) U θ) (hθB : ∀ x ∈ U, θ x ∈ B)
    {Ψ : P × (ℝ × ℝ) → ℝ × ℝ} (h : c51_MapHyp B Ψ) :
    IsScCyl δ h0 hmono k U fun x p => F x (Ψ (θ x, p)) := by
  refine hF.famP hU h.isOpen hθ hθB (fun n => c51_isScFam k δ h0 hmono n h.hyp) (fun ℓ => ℓ)
    fun x hx ℓ v hv => ?_
  have hp := hθB x hx
  obtain ⟨c, M, hc⟩ := h.hyp.cond hp
  have e2 := c51_comp_congr hc (fun _ => 1) hv
  filter_upwards [c51_coeFn_core k δ h0 hmono h hp 0 v, e2] with p h1 h2
  refine h1.trans ?_
  rw [one_mul, one_mul] at h2
  refine h2.trans (congrArg ℓ ?_)
  obtain ⟨j, hj⟩ := rot0_eq (Ψ (θ x, p)).2
  have hq : Function.Periodic (fun t => F x ((Ψ (θ x, p)).1, t)) 1 := fun t => hper x hx _ t
  change F x ((Ψ (θ x, p)).1, GWMemoir.Neck.rot 0 (Ψ (θ x, p)).2) = _
  rw [hj]
  simpa using (hq.int_mul j) (Ψ (θ x, p)).2

end Compositions

/-! ## 3. Translations and wide cut-offs on the neck -/

/-- Translation in `s`. -/
lemma shift (hU : IsScDomain X U) (hF : IsScCyl δ h0 hmono k U F) (c : ℝ) :
    IsScCyl δ h0 hmono k U fun x p => F x (p.1 - c, p.2) := by
  refine hF.op hU (GWMemoir.Neck.Trans257.wide257_T δ h0 hmono k c) fun x _ ℓ v hv => ?_
  have q := (measurePreserving_shT c 0).quasiMeasurePreserving
  filter_upwards [val_shH c 0 v, q.ae hv, ae_snd_mem] with p h1 h2 h3
  refine h1.trans (h2.trans ?_)
  have : GWMemoir.Neck.shT c 0 p = (p.1 - c, p.2) := Prod.ext rfl (rot_of_mem h3)
  rw [this]

lemma sum (hU : IsScDomain X U) {ι : Type} (s : Finset ι) {f : ι → X 0 → ℝ × ℝ → V}
    (hf : ∀ i ∈ s, IsScCyl δ h0 hmono k U (f i)) :
    IsScCyl δ h0 hmono k U fun x p => ∑ i ∈ s, f i x p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine isScCyl_const (F := fun _ => (0 : V)) hU fun ℓ m => ⟨0, ?_⟩
    filter_upwards [val_zero_ae (k := k + m) (hd := δ_nonneg δ h0 hmono m)] with p h1
    exact h1.trans (map_zero ℓ).symm
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add hU
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

section Neck

variable {a : X 0 → ℂ} (hU : IsScDomain X U) (ha : IsScSmooth (F := ScBanach.const ℂ) U a)
  (ha' : ∀ x ∈ U, ‖a x‖ < 1 / 2)

include hU ha ha'

open Classical in
/-- **`χ(s - R/2) F(R - s, ϑ - t)`** for `χ` smooth with compact support, and `0` at `a = 0`. -/
theorem wideY (hF : IsScCyl δ h0 hmono k U F) (hper : ∀ x ∈ U, ∀ s t, F x (s, t + 1) = F x (s, t))
    {β : ℝ → ℝ} (hβ : IsCutoff β) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {N : ℕ} (hχN : ∀ y, (N : ℝ) ≤ |y| → χ y = 0) :
    IsScCyl δ h0 hmono k U fun x p => if a x = 0 then 0 else
      χ (p.1 - glLength (a x) / 2) • F x (glLength (a x) - p.1, glTwist (a x) - p.2) := by
  have h1 : ∀ j : ℕ, IsScCyl δ h0 hmono k U fun x p => if a x = 0 then 0 else
      Trans257.wide257_g β χ N j (p.1 - Trans257.wide257_ctr N j - glLength (a x) / 2) •
        F x (glLength (a x) - p.1, glTwist (a x) - p.2) := fun j => by
    have hm : MidCut (Trans257.wide257_g β χ N j) :=
      ⟨Trans257.wide257_contDiff_g hβ hχ N j, fun x hx => Trans257.wide257_g_zero hβ χ N j hx⟩
    have h2 := ((hF.shift hU (Trans257.wide257_ctr N j)).midY hU ha ha'
      (fun x hx s t => hper x hx _ t) hm).shift hU (Trans257.wide257_ctr N j)
    refine h2.congr fun x _ => funext fun p => ?_
    by_cases h : a x = 0
    · simp only [if_pos h]
    · simp only [if_neg h]
      congr 2
      refine Prod.ext ?_ rfl
      change glLength (a x) - (p.1 - _) - _ = _
      ring
  refine (IsScCyl.sum hU (Finset.range (2 * N + 1)) fun j _ => h1 j).congr fun x _ => funext fun p => ?_
  by_cases h : a x = 0
  · simp only [if_pos h, Finset.sum_const_zero]
  · simp only [if_neg h]
    rw [← Finset.sum_smul, ← Trans257.wide257_sum_g hβ hχN (p.1 - glLength (a x) / 2)]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring_nf

open Classical in
/-- `φ(s - R/2 - M) F` for a cut-off `φ`, and `F` at `a = 0`. -/
theorem lowAt (hF : IsScCyl δ h0 hmono k U F) {φ : ℝ → ℝ} (hφ : IsCutoff φ) (M : ℝ) :
    IsScCyl δ h0 hmono k U fun x p =>
      if a x = 0 then F x p else φ (p.1 - glLength (a x) / 2 - M) • F x p := by
  refine (((hF.shift hU (-M)).low hU ha ha' hφ).shift hU M).congr fun x _ => funext fun p => ?_
  simp only [sub_neg_eq_add, sub_add_cancel]
  by_cases h : a x = 0
  · simp only [if_pos h]
  · simp only [if_neg h]
    ring_nf

end Neck

/-! ## 4. Locality -/

/-- Being a sc-smooth family is local in the parameter. -/
theorem of_local_nhds (hU : IsScDomain X U)
    (h : ∀ x ∈ U, ∃ W : Set (X 0), IsOpen W ∧ x ∈ W ∧ IsScCyl δ h0 hmono k (U ∩ W) F) :
    IsScCyl δ h0 hmono k U F := fun ℓ => by
  classical
  let r : X 0 → (Zs δ h0 hmono k) 0 := fun x =>
    if hx : ∃ v : (Zs δ h0 hmono k) 0, HasVal δ h0 hmono v fun p => ℓ (F x p) then hx.choose else 0
  have hr : ∀ x ∈ U, HasVal δ h0 hmono (r x) fun p => ℓ (F x p) := fun x hx => by
    obtain ⟨W, -, hxW, hW⟩ := h x hx
    obtain ⟨r', -, hr'⟩ := hW ℓ
    have hx' : ∃ v : (Zs δ h0 hmono k) 0, HasVal δ h0 hmono v fun p => ℓ (F x p) :=
      ⟨_, hr' x ⟨hx, hxW⟩⟩
    simp only [r, dif_pos hx']
    exact hx'.choose_spec
  refine ⟨r, IsScSmooth.of_locally hU fun x hx => ?_, hr⟩
  obtain ⟨W, hWo, hxW, hW⟩ := h x hx
  obtain ⟨r', h1, hr'⟩ := hW ℓ
  exact ⟨W, hWo, hxW, IsScSmooth.congr (hU.inter_isOpen hWo)
    (fun y hy => (hr' y hy).unique (hr y hy.1)) h1⟩

/-! ## 5. Smooth functions with compact support -/

section Test

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {θ : X 0 → P}

/-- Multiplication by a smooth function `b(θ(x), p)` carried by a compact subset of the open strip. -/
theorem mulTest (hU : IsScDomain X U) (hF : IsScCyl δ h0 hmono k U F)
    (hθ : IsScSmooth (F := ScBanach.const P) U θ) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKs : K ⊆ openStrip) {b : P × (ℝ × ℝ) → ℝ} (hb : ContDiff ℝ ∞ b)
    (hbK : ∀ z : P × (ℝ × ℝ), z.2 ∉ K → b z = 0) :
    IsScCyl δ h0 hmono k U fun x p => b (θ x, p) • F x p :=
  hF.reparam hU hθ (B := univ) (fun _ _ => mem_univ _) hK hKs
    ⟨isOpen_univ, hb, hbK, contDiff_snd, fun _ _ => rp255_cond_id hKs⟩

end Test

end IsScCyl

/-! ## 6. Substitution in class three -/

section Subst

variable {N : ℕ} {ι : Type} [Fintype ι] {α : ι → (Fin N → ℝ) → ℝ}
  (hα : ∀ i, ContDiff ℝ ∞ (α i))

private abbrev fac3 (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (ι : Type) [Fintype ι] :
    ScBanach := finPiSc fun _ : ι => Zs δ h0 hmono 3

private def lvl3 (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (m : ℕ)
    (x : ((argSc δ h0 hmono N).prod (fac3 δ h0 hmono ι)) m) : (Zs δ h0 hmono 3) m :=
  saQJV_mulOp (by omega : 3 ≤ 3 + m) (by omega : 2 ≤ 3 + m) (le_refl (3 + m))
    (δ_nonneg δ h0 hmono m) hα x.1 x.2

private lemma val_lvl3 (m : ℕ) (x : ((argSc δ h0 hmono N).prod (fac3 δ h0 hmono ι)) m) :
    (valCLM (3 + m) (δ_nonneg δ h0 hmono m) (lvl3 hα δ h0 hmono m x) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => ∑ i, α i (x.1.1 + fun l => valCLM (3 + m) (δ_nonneg δ h0 hmono m) (x.1.2 l) p) *
        valCLM (3 + m) (δ_nonneg δ h0 hmono m) (x.2 i) p :=
  saQJV_val_mulOp _ _ _ _ _ _ _

private lemma lvl3_toBase (m : ℕ) (x : ((argSc δ h0 hmono N).prod (fac3 δ h0 hmono ι)) m) :
    (Zs δ h0 hmono 3).toBase m (lvl3 hα δ h0 hmono m x) =
      lvl3 hα δ h0 hmono 0 (((argSc δ h0 hmono N).prod (fac3 δ h0 hmono ι)).toBase m x) := by
  have e : ((argSc δ h0 hmono N).prod (fac3 δ h0 hmono ι)).toBase m x =
      (((x.1.1, fun l => (Zs δ h0 hmono 3).toBase m (x.1.2 l)),
        fun i => (Zs δ h0 hmono 3).toBase m (x.2 i)) :
        ((argSc δ h0 hmono N).prod (fac3 δ h0 hmono ι)) 0) := by
    rw [ScBanach.prod_toBase, ScBanach.prod_toBase, ScBanach.const_toBase]
    exact Prod.ext (Prod.ext rfl (finPiScale_toBase _ m x.1.2)) (finPiScale_toBase _ m x.2)
  rw [e]
  have hv : ∀ u : (Zs δ h0 hmono 3) m,
      valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) ((Zs δ h0 hmono 3).toBase m u) =
        valCLM (3 + m) (δ_nonneg δ h0 hmono m) u := fun u => val_toBaseOff 3 δ h0 hmono m u
  apply valCLM_injective
  refine (hv _).trans ?_
  apply Lp.ext
  filter_upwards [val_lvl3 hα m x, val_lvl3 hα 0
    (((x.1.1, fun l => (Zs δ h0 hmono 3).toBase m (x.1.2 l)),
        fun i => (Zs δ h0 hmono 3).toBase m (x.2 i)) :
        ((argSc δ h0 hmono N).prod (fac3 δ h0 hmono ι)) 0)] with p h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  refine Finset.sum_congr rfl fun i _ => ?_
  refine congrArg₂ (· * ·) (congrArg (α i) (congrArg (x.1.1 + ·) (funext fun l => ?_))) ?_
  · exact (congrArg (fun f : Lp ℝ 2 cyl => f p) (hv (x.1.2 l))).symm
  · exact (congrArg (fun f : Lp ℝ 2 cyl => f p) (hv (x.2 i))).symm

private lemma lvl3_isScSmooth : IsScSmooth
    (univ : Set (((argSc δ h0 hmono N).prod (fac3 δ h0 hmono ι)) 0)) (lvl3 hα δ h0 hmono 0) := by
  refine IsScSmooth.of_contDiffOn_levels (isScDomain_univ _)
    (fun m x _ => ⟨_, lvl3_toBase hα m x⟩) fun m => ?_
  have e : levelMap (lvl3 hα δ h0 hmono 0) m = lvl3 hα δ h0 hmono m :=
    funext fun x => levelMap_eq_of_toBase_eq (lvl3_toBase hα m x)
  rw [e]
  have hM : ContDiff ℝ ∞ (saQJV_mulOp (ι := ι) (by omega : 3 ≤ 3 + m) (by omega : 2 ≤ 3 + m)
    (le_refl (3 + m)) (δ_nonneg δ h0 hmono m) hα) := saQJVCk_contDiff_mulOp _ _ _ _ _
  exact ((hM.comp contDiff_fst).clm_apply contDiff_snd).contDiffOn

end Subst

/-- **Substitution in class three**: `Φ(c(x) + F(x)) H(x)` with `Φ` smooth. -/
theorem IsScCyl.subst₃ [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (hU : IsScDomain X U)
    {Φ : V → W →L[ℝ] V'} (hΦ : ContDiff ℝ ∞ Φ) {c : X 0 → V}
    (hc : ∀ ℓ : V →L[ℝ] ℝ, IsScSmooth (F := ScBanach.const ℝ) U fun x => ℓ (c x))
    (hF : IsScCyl δ h0 hmono 3 U F) {H : X 0 → ℝ × ℝ → W} (hH : IsScCyl δ h0 hmono 3 U H) :
    IsScCyl δ h0 hmono 3 U fun x p => Φ (c x + F x p) (H x p) := by
  intro ℓ
  let K : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := (Module.finBasis ℝ V).equivFunL
  let b := Module.finBasis ℝ W
  let α : Fin (Module.finrank ℝ W) → (Fin (Module.finrank ℝ V) → ℝ) → ℝ := fun i z =>
    ℓ (Φ (K.symm z) (b i))
  have hα : ∀ i, ContDiff ℝ ∞ (α i) := fun i =>
    ℓ.contDiff.comp ((hΦ.comp K.symm.contDiff).clm_apply contDiff_const)
  choose r hr hrv using fun l => hF ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Module.finrank ℝ V) => ℝ) l).comp K.toContinuousLinearMap)
  choose g hg hgv using fun i => hH (LinearMap.toContinuousLinearMap (b.coord i))
  have hc' : IsScSmooth (F := ScBanach.const (Fin (Module.finrank ℝ V) → ℝ)) U
      (fun x => K (c x)) := isScSmooth_const_pi hU fun l =>
        hc ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Module.finrank ℝ V) => ℝ) l).comp K.toContinuousLinearMap)
  have h1 : IsScSmooth (F := argSc δ h0 hmono _) U
      (fun x => ((K (c x), fun l => r l x) : (argSc δ h0 hmono _) 0)) :=
    IsScSmooth.scPair hU hc' (saQJVB_isScSmooth_pi hU hr)
  have h2 : IsScSmooth (F := (argSc δ h0 hmono _).prod (fac3 δ h0 hmono _)) U
      (fun x => (((K (c x), fun l => r l x), fun i => g i x) :
        ((argSc δ h0 hmono _).prod (fac3 δ h0 hmono _)) 0)) :=
    IsScSmooth.scPair hU h1 (saQJVB_isScSmooth_pi hU hg)
  refine ⟨fun x => lvl3 hα δ h0 hmono 0 ((K (c x), fun l => r l x), fun i => g i x),
    IsScSmooth.comp hU (isScDomain_univ _) (lvl3_isScSmooth hα) h2 (mapsTo_univ _ _), ?_⟩
  intro x hx
  filter_upwards [val_lvl3 hα 0 (((K (c x), fun l => r l x), fun i => g i x) :
      ((argSc δ h0 hmono _).prod (fac3 δ h0 hmono _)) 0),
    ae_all_iff.2 fun l => hrv l x hx, ae_all_iff.2 fun i => hgv i x hx] with p h1 h2 h3
  refine h1.trans ?_
  have e1 : (K (c x) + fun l => valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (r l x) p) =
      K (c x + F x p) := by
    rw [map_add]; exact congrArg _ (funext h2)
  have e2 : H x p = ∑ i, b.coord i (H x p) • b i := (b.sum_repr (H x p)).symm
  simp only [e1]
  conv_rhs => rw [e2, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  refine congrArg₂ (· * ·) (h3 i) ?_
  change ℓ (Φ (K.symm (K (c x + F x p))) (b i)) = _
  rw [K.symm_apply_apply]

/-! ## 7. Smooth functions of the point, the parameter and a family -/

section SmoothSubst

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {θ : X 0 → P}

/-- A test function on the cylinder. -/
theorem isScCyl_test (hU : IsScDomain X U) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    IsScCyl δ h0 hmono k U fun _ => φ :=
  isScCyl_const hU fun ℓ m => ⟨ℓ 1 • toH (k + m) (δ_nonneg δ h0 hmono m) hφ, by
    filter_upwards [val_smul_ae (k := k + m) (hd := δ_nonneg δ h0 hmono m) (ℓ 1)
      (toH (k + m) (δ_nonneg δ h0 hmono m) hφ),
      val_toH (m := k + m) (hδ := δ_nonneg δ h0 hmono m) hφ] with p h1 h2
    refine h1.trans ((congrArg (ℓ 1 * ·) h2).trans ?_)
    have : ℓ (φ p) = φ p • ℓ 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [this, smul_eq_mul, mul_comm]⟩

/-- A compact subset of the plane lies in a strip of bounded functions `φ(s)`, `φ = 1` on it. -/
lemma exists_isTest_one {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∃ φ : ℝ × ℝ → ℝ, IsTest φ ∧ ∀ p ∈ K, φ p = 1 := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  let f : ContDiffBump (0 : ℝ) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  refine ⟨fun p => f p.1, ⟨f.contDiff.comp contDiff_fst, fun _ _ => rfl, |R| + 2, fun s _ hs => ?_⟩,
    fun p hp => ?_⟩
  · refine f.zero_of_le_dist ?_
    rw [Real.dist_eq, sub_zero]; exact hs.le
  · refine f.one_of_mem_closedBall ?_
    have h1 : ‖p‖ ≤ R := by simpa using hR hp
    rw [mem_closedBall_zero_iff]
    exact (norm_fst_le p).trans (h1.trans ((le_abs_self R).trans (by linarith [le_refl |R|] : |R| ≤ |R| + 1)))

/-- A smooth function `b(θ(x), p)` carried by a compact subset of the open strip. -/
theorem isScCyl_smoothFamily (hU : IsScDomain X U) (hθ : IsScSmooth (F := ScBanach.const P) U θ)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : K ⊆ openStrip) {b : P × (ℝ × ℝ) → V}
    (hb : ContDiff ℝ ∞ b) (hbK : ∀ z : P × (ℝ × ℝ), z.2 ∉ K → b z = 0) :
    IsScCyl δ h0 hmono k U fun x p => b (θ x, p) := fun ℓ => by
  obtain ⟨φ, hφ, h1⟩ := exists_isTest_one hK
  obtain ⟨r, hr, hv⟩ := (isScCyl_test (δ := δ) (h0 := h0) (hmono := hmono) (k := k) hU hφ).mulTest hU
    hθ hK hKs (b := fun z => ℓ (b z)) (ℓ.contDiff.comp hb) (fun z hz => by rw [hbK z hz, map_zero])
    (ContinuousLinearMap.id ℝ ℝ)
  refine ⟨r, hr, fun x hx => (hv x hx).congr (Eventually.of_forall fun p => ?_)⟩
  by_cases hp : p ∈ K
  · simp [h1 p hp]
  · simp [hbK (θ x, p) hp]

/-- A smooth cut-off between a compact subset of the open strip and a larger one. -/
lemma exists_strip_cutoff {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : K ⊆ openStrip) :
    ∃ (K' : Set (ℝ × ℝ)) (e : ℝ × ℝ → ℝ), IsCompact K' ∧ K' ⊆ openStrip ∧ ContDiff ℝ ∞ e ∧
      (∀ p, p ∉ K' → e p = 0) ∧ ∀ p ∈ K, e p = 1 := by
  obtain ⟨K', e, h1, h2, -, h3, h4, h5⟩ := rp255_exists_cutoff hK hKs
  exact ⟨K', e, h1, h2, h3, fun p hp => image_eq_zero_of_notMem_tsupport fun h => hp (h4 h), h5⟩

/-- **Substitution of a family in a smooth function of the point and the parameter**:
`b(p) Φ(θ(x), p, c(x) + F(x)(p))`, with `b` carried by a compact subset of the open strip. -/
theorem IsScCyl.smoothSubst [FiniteDimensional ℝ V] (hU : IsScDomain X U)
    (hθ : IsScSmooth (F := ScBanach.const P) U θ) {c : X 0 → V}
    (hc : ∀ ℓ : V →L[ℝ] ℝ, IsScSmooth (F := ScBanach.const ℝ) U fun x => ℓ (c x))
    (hF : IsScCyl δ h0 hmono 3 U F) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : K ⊆ openStrip)
    {b : ℝ × ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hbK : ∀ p, p ∉ K → b p = 0)
    {Φ : (P × (ℝ × ℝ)) × V → V'} (hΦ : ContDiff ℝ ∞ Φ) :
    IsScCyl δ h0 hmono 3 U fun x p => b p • Φ ((θ x, p), c x + F x p) := by
  obtain ⟨K', e, hK', hK's, he, he0, he1⟩ := exists_strip_cutoff hK hKs
  have h1 : IsScCyl δ h0 hmono 3 U fun _ p => ((0 : P), e p • p) :=
    isScCyl_smoothFamily (b := fun z : P × (ℝ × ℝ) => ((0 : P), e z.2 • z.2)) hU hθ hK' hK's
      (contDiff_const.prodMk ((he.comp contDiff_snd).smul contDiff_snd))
      (fun z hz => by rw [he0 _ hz, zero_smul]; rfl)
  have h2 := h1.prodMk hU hF
  have h3 : IsScCyl δ h0 hmono 3 U fun _ => b :=
    isScCyl_smoothFamily (b := fun z : P × (ℝ × ℝ) => b z.2) hU hθ hK hKs (hb.comp contDiff_snd)
      (fun z hz => hbK _ hz)
  have hΦ' : ContDiff ℝ ∞ fun v : (P × (ℝ × ℝ)) × V =>
      (ContinuousLinearMap.id ℝ ℝ).smulRight (Φ v) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ V' (ContinuousLinearMap.id ℝ ℝ)).contDiff.comp hΦ
  have hc' : ∀ ℓ : (P × (ℝ × ℝ)) × V →L[ℝ] ℝ, IsScSmooth (F := ScBanach.const ℝ) U
      fun x => ℓ ((θ x, 0), c x) := fun ℓ => by
    have e1 : (fun x => ℓ ((θ x, 0), c x)) = fun x =>
        ScOperator.ofConst (ℓ.comp ((ContinuousLinearMap.inl ℝ (P × (ℝ × ℝ)) V).comp
          (ContinuousLinearMap.inl ℝ P (ℝ × ℝ)))) 0 (θ x) +
          ℓ.comp (ContinuousLinearMap.inr ℝ (P × (ℝ × ℝ)) V) (c x) := funext fun x => by
      change _ = ℓ ((θ x, 0), 0) + ℓ (0, c x)
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [e1]
    exact IsScSmooth.add (F := ScBanach.const ℝ) hU (IsScSmooth.comp hU (isScDomain_univ _)
      ((ScOperator.ofConst _).isScSmooth (isScDomain_univ _)) hθ (mapsTo_univ _ _)) (hc _)
  refine (IsScCyl.subst₃ hU hΦ' hc' h2 h3).congr fun x _ => funext fun p => ?_
  by_cases hp : p ∈ K
  · simp [he1 p hp]
  · simp [hbK p hp]

end SmoothSubst

end GWMemoir.General
