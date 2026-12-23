import GWMemoir.P1He14
import GWMemoir.P1CptEtaObj
import GWMemoir.P1Hi16

/-!
# The section spaces of two atlases at one node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66), for the space
`H^{3,δ₀}_c(u₀*TS²)` on `twoSpheres` with two atlases `A`, `B` with the standard necks.

* **`p1kk_lin`**: an sc-smooth map near `0` which is compatible with two linear maps `e`, `f` into
  one vector space, `f` injective, is the restriction of an sc-operator;
* **`p1kk_exists_one`**: there is an sc-operator between the spaces of the two atlases which keeps
  the sections.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff stdCutoff isCutoff_stdCutoff)

/-! ## 1. Local sc-smooth maps which are linear -/

section Lin

variable {E F : ScBanach} {Y : Type} [AddCommGroup Y] [Module ℝ Y]

/-- **A local sc-smooth map given by linear data is an sc-operator.** -/
theorem p1kk_lin (e : E 0 →ₗ[ℝ] Y) (f : F 0 →ₗ[ℝ] Y) (hf : Injective f) {V : Set (E 0)}
    (hV : IsOpen V) (h0 : (0 : E 0) ∈ V) {X : E 0 → F 0} (hX : IsScSmooth V X)
    (h : ∀ x ∈ V, f (X x) = e x) : ∃ T : ScOperator E F, ∀ x, f (T 0 x) = e x := by
  have hX0 : IsSc0 E F V X := hX 0
  have hVn : ∀ n, IsOpen (E.lvlSet V n) := fun n => hV.preimage (E.toBase n).continuous
  have h0n : ∀ n, (0 : E n) ∈ E.lvlSet V n := fun n => by
    rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  -- the values on every level
  have hex : ∀ n (x : E n), ∃ y : F n, f (F.toBase n y) = e (E.toBase n x) := fun n x => by
    have hc : Tendsto (fun t : ℝ => t • x) (𝓝[≠] 0) (𝓝 (0 : E n)) := by
      have h1 : Continuous fun t : ℝ => t • x := continuous_id.smul continuous_const
      have h2 := h1.tendsto 0
      rw [zero_smul] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht0⟩ := ((hc.eventually ((hVn n).mem_nhds (h0n n))).and
      self_mem_nhdsWithin).exists
    refine ⟨t⁻¹ • levelMap X n (t • x), ?_⟩
    have ht' : t • x ∈ E.lvlSet V n := ht
    rw [map_smul, map_smul, hX0.toBase_levelMap ht', h _ ht, map_smul, map_smul, smul_smul,
      inv_mul_cancel₀ ht0, one_smul]
  have hinj : ∀ n, Injective fun y : F n => f (F.toBase n y) := fun n y y' hy =>
    F.toBase_injective n (hf hy)
  choose T hT using hex
  let L : ∀ n, E n →ₗ[ℝ] F n := fun n =>
    { toFun := T n
      map_add' := fun x y => hinj n (by simp only [map_add, hT])
      map_smul' := fun c x => hinj n (by simp only [map_smul, hT, RingHom.id_apply]) }
  have hL : ∀ n, Continuous (L n) := fun n => by
    refine continuous_of_continuousAt_zero (L n) ?_
    have h1 : ContinuousAt (levelMap X n) 0 :=
      (hX0.continuousOn n).continuousAt ((hVn n).mem_nhds (h0n n))
    refine h1.congr ?_
    filter_upwards [(hVn n).mem_nhds (h0n n)] with x hx
    refine hinj n ?_
    change f (F.toBase n (levelMap X n x)) = f (F.toBase n (T n x))
    rw [hX0.toBase_levelMap hx, h _ hx, hT]
  refine ⟨⟨fun n => ⟨L n, hL n⟩, fun n x => hinj n ?_⟩, fun x => hT 0 x⟩
  change f (F.toBase n (F.incl n (T (n + 1) x))) = f (F.toBase n (T n (E.incl n x)))
  rw [← ScScale.toBase_succ, hT, hT, ← ScScale.toBase_succ]

end Lin

/-- A constant map into a finite-dimensional space is sc-smooth. -/
lemma p1kk_const {S : ScBanach} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {V : Set (S 0)}
    (hV : IsOpen V) (w : W) : IsScSmooth (F := ScBanach.const W) V fun _ => w :=
  isScSmooth_const_of_mem_smooth (p1nsi_isScDomain hV)
    ((ScScale.mem_smooth_iff _).2 fun n => ⟨w, ScBanach.const_toBase W n w⟩)

/-! ## 2. The section as a linear map -/

section Eta

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- The section of a point, as a linear map. -/
def p1kkEtaL : (p1NEuSc hA δ h0 hmono hD) 0 →ₗ[ℝ] Section E2 twoSpheres where
  toFun := p1NEta hA δ h0 hmono hD
  map_add' := p1ce_eta_add hA δ h0 hmono hD
  map_smul' c x := by
    have h := p1NEta_spec hA δ h0 hmono hD x
    exact p1NEta_eq hA δ h0 hmono hD (h.1.smul c) (h.2.2.1.smul c)

lemma p1kkEtaL_apply (x : (p1NEuSc hA δ h0 hmono hD) 0) :
    p1kkEtaL hA δ h0 hmono hD x = p1NEta hA δ h0 hmono hD x := rfl

/-- A point is determined by its section. -/
theorem p1kk_eta_inj : Injective (p1NEta hA δ h0 hmono hD) := fun x x' h => by
  have h1 := (p1NEta_spec hA δ h0 hmono hD x).2.2.1
  have h2 := (p1NEta_spec hA δ h0 hmono hD x').2.2.1
  rw [h] at h1
  exact Subtype.ext (secRep_unique (A := p1NAtlas A hA) h1 h2)

end Eta

/-! ## 3. Two atlases -/

section Two

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  {δ : ℕ → ℝ} (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hDB : P1NDense hB δ h0 hmono) (hGA : GlueCharts A) (hGB : GlueCharts B)
  (hs1 : ∀ j, A.s0 j = 1) (hsB : ∀ j, B.s0 j = 1) (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw)

/-- Two points with the same map over `a = 0` have the same section. -/
lemma p1kk_eta_of_map0 (T : P1hdTw twoSpheres) {η η' : Section E2 twoSpheres} {y : twoSpheres.S}
    (h : p1hfMap0 T η y = p1hfMap0 T η' y) : η y = η' y :=
  p1ng1_ex_inj (p1NFold y) (p1Mob_injective (T.c y) h)

include hGA hGB hs1 hsB hδ0 hδ hW in
/-- **The section spaces of two atlases** with the standard necks starting at `s₀ = 1`: the change
of atlas is an sc-operator. -/
theorem p1kk_exists_one : ∃ S : ScOperator (p1NEuSc hA δ h0 hmono hD) (p1NEuSc hB δ h0 hmono hDB),
    ∀ x, p1NEta hB δ h0 hmono hDB (S 0 x) = p1NEta hA δ h0 hmono hD x := by
  set EA := p1NEuSc hA δ h0 hmono hD with hEA
  set EB := p1NEuSc hB δ h0 hmono hDB with hEB
  let T : P1hdTw twoSpheres := P1hdTw.of twoSpheres p1Std
  obtain ⟨N, hNo, hN0, hN, HC, HT⟩ := p1he_lift_hf_witness (h0 := h0) (hmono := hmono) (hA := hA)
    (hD := hD) hs1 T
  obtain ⟨N', hN'o, hN'0, hN', -, -⟩ := p1he_lift_hf_witness (h0 := h0) (hmono := hmono) (hA := hB)
    (hD := hDB) hsB T
  have hNd := p1nsi_isScDomain (Y := EA) hNo
  obtain ⟨V, hVo, h0V, hVN, X, hX, -, -, HX⟩ := p1he_lift_hf hA hD hGA hs1 hB hDB hGB
    (p1n_sigDisc_of_one hB hsB) hsB hδ0 hδ hW isCutoff_stdCutoff T T HC (S := EA) hNo
    (a := fun _ => (0 : ℂ)) (p1kk_const (W := ℂ) hNo _)
    (x := fun x => x) ((ScOperator.id EA).isScSmooth hNd)
    (P := fun _ => ((0 : ℂ), (0 : P1tcW))) (p1kk_const (W := ℂ × P1tcW) hNo _)
    (fun _ _ => (HT 0).1) (fun _ _ => Iff.rfl) hN0 rfl (fun x _ => ((HT 0).2 x).1)
    (fun x hx => hN x hx) hN'o (fun x hx => (hN' x hx).imp fun _ h => h.1) hN'0
    (fun y => by rw [p1NEta_zero, ← ((HT 0).2 0).2.1 y, p1NEta_zero])
    (fun y => by rw [p1NEta_zero, ← ((HT 0).2 0).2.2 y, p1NEta_zero]) one_pos
  have hkey : ∀ x ∈ V, p1NEta hB δ h0 hmono hDB (X x) = p1NEta hA δ h0 hmono hD x := fun x hx => by
    obtain ⟨-, -, -, -, r, -⟩ := HX x hx
    funext y
    rcases y with y | y
    · exact p1kk_eta_of_map0 T (((r rfl y).1).trans (((HT 0).2 x).2.1 y).symm)
    · exact p1kk_eta_of_map0 T (((r rfl y).2).trans (((HT 0).2 x).2.2 y).symm)
  exact p1kk_lin (p1kkEtaL hA δ h0 hmono hD) (p1kkEtaL hB δ h0 hmono hDB)
    (p1kk_eta_inj hB δ h0 hmono hDB) hVo h0V hX hkey

end Two

/-! ## 4. The spaces of two tree charts with a ghost sphere -/

/-- **The tree chart `C₀` with the weights of `C`.** -/
abbrev p1kkRe {m m' : ℕ} {T : SphTree m} {c : NTCentre T} {T' : SphTree m'} {c' : NTCentre T'}
    (C : NTChart T c) (C₀ : NTChart T' c') : NTChart T' c' :=
  { C₀ with δ := C.δ, hδ0 := C.hδ0, hmono := C.hmono, hδ := C.hδ }

section Tree

variable (C C₀ : NTChart sphTree2 ntCentre2)

local notation "C'" => p1kkRe C C₀

/-- The inclusion of `E_c` in the space of the sections on `twoSpheres`. -/
def p1kkIn (hle : P1NBLe C) :
    ScOperator (ntEuSc C) (p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)) :=
  p1ccCod (F := blocks (p1NAtlas (ntA2 C) (p1nb_isStdNeck C)) C.δ C.h0 C.hmono)
    ⟨fun n => ((blocks C.A C.δ C.h0 C.hmono).levelSub (ntEu C) n).subtypeL, fun _ _ => rfl⟩
    (p1n_isScSubspace_Eu (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C))
    fun x => hle x.1 x.2

/-- An operator with values in an sc-subspace, with values in the ambient space. -/
def p1kkSub {E F : ScBanach} {V : Submodule ℝ (F 0)} (hV : F.IsScSubspace V)
    (R : ScOperator E (F.ofSubspace hV)) : ScOperator E F where
  lvl n := ((F.levelSub V n).subtypeL).comp (R n)
  incl_comm n x := congrArg Subtype.val (R.incl_comm n x)

lemma p1kkSub_apply {E F : ScBanach} {V : Submodule ℝ (F 0)} (hV : F.IsScSubspace V)
    (R : ScOperator E (F.ofSubspace hV)) (x : E 0) : p1kkSub hV R 0 x = (R 0 x).1 := rfl

/-- An operator into the sections on `twoSpheres` with values vanishing at `inl e₀`, as an operator
into `E_c`. -/
theorem p1kk_exists_out (hEc : P1TripEc C) {E : ScBanach}
    (R : ScOperator E (p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)))
    (hR : ∀ x, p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (R 0 x)
      (Sum.inl (pt 0)) = 0) :
    ∃ S : ScOperator E (ntEuSc C), ∀ x, (S 0 x).1 = (R 0 x).1 := by
  have hmem : ∀ x, (R 0 x).1 ∈ ntEu C := fun x => by
    obtain ⟨k1, -, k2, -⟩ := p1NEta_spec (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
      (R 0 x)
    exact hEc _ (R 0 x).2 ⟨_, k1, k2, hR x⟩
  exact ⟨p1ccCod (F := blocks C.A C.δ C.h0 C.hmono) (p1kkSub
    (p1n_isScSubspace_Eu (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)) R)
    (nt_isScSubspace_Eu C) hmem, fun x => p1ccCod_val _ _ _ x⟩

lemma p1kkIn_apply (hle : P1NBLe C) (x : (ntEuSc C) 0) : p1kkIn C hle 0 x = p1nbIncl C hle x := rfl

variable {C C₀}

/-- **The section spaces of two tree charts with a ghost sphere**: an sc-operator which keeps the
sections. -/
theorem p1kk_exists_T (hle : P1NBLe C) (hE : P1TripObjE0 C) (h1 : ∀ j, (ntA2 C).s0 j = 1)
    (hle' : P1NBLe C') (hEc' : P1TripEc C') (h1' : ∀ j, (ntA2 C').s0 j = 1)
    {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw) : ∃ S : ScOperator (ntEuSc C) (ntEuSc C'), ∀ x,
    p1NEta (p1nb_isStdNeck C') C.δ C.h0 C.hmono (p1nb_dense C') (p1nbIncl C' hle' (S 0 x)) =
      p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nbIncl C hle x) := by
  obtain ⟨T, hT⟩ := p1kk_exists_one (p1nb_isStdNeck C) (p1nb_isStdNeck C') C.h0 C.hmono
    (p1nb_dense C) (p1nb_dense C') (p1nb_glueCharts C) (p1nb_glueCharts C') h1 h1' C.hδ0 C.hδ hW
  let R : ScOperator (ntEuSc C) (p1NEuSc (p1nb_isStdNeck C') C.δ C.h0 C.hmono (p1nb_dense C')) :=
    T.comp (p1kkIn C hle)
  have hR : ∀ x, p1NEta (p1nb_isStdNeck C') C.δ C.h0 C.hmono (p1nb_dense C') (R 0 x) =
      p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nbIncl C hle x) := fun x =>
    hT (p1kkIn C hle 0 x)
  obtain ⟨S, hS⟩ := p1kk_exists_out C' hEc' R fun x => by rw [hR]; exact p1to_eta_zero C hle hE x
  exact ⟨S, fun x => (congrArg _ (Subtype.ext ((p1nbIncl_val C' hle' _).trans (hS x)))).trans
    (hR x)⟩

end Tree

end GWMemoir
