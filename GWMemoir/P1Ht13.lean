import GWMemoir.P1Ht12

/-!
# The fibres over the chart at a twisted nodal centre are the forms of class `(2, δ₀)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 7–8), §2.4 and
Theorem 1.10 (p. 8), for the charts of `GWMemoir.P1Hf3`.

* `p1ht_Tr_H`, `p1ht_Tr_B`: the maps `H`, `B` of `p1bu1TrN` are those of `p1byTr`;
* **`p1ht_class_H`**, **`p1ht_class_B`**: they keep the class `(2, δ)`;
* **`p1ht_at_ne`**: over `a ≠ 0`, `{v | ρ_a v = v}` is the space of the forms of class `(2, δ)`
  along the untwisted glued map;
* **`p1ht_at_class`**: the fibre over every point of the chart is, by `p1htAt`, the space of the
  forms of class `(2, δ₀)` along the map of the object.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The gluing of forms along the glued map -/

section Gen

variable {a : ℂ} (T T' : P1Bu1Tr E2 a) (hc : T.χ = T'.χ)
include hc

/-- The gluing depends on `Γ` only where `χ ≠ 0`. -/
lemma p1ht_gen_H (hM : T.M = T'.M) (hK : T.K = T'.K) (hΓ : ∀ z, T.χ z ≠ 0 → T.Γ z = T'.Γ z)
    (F : Form E2 twoSpheres) : T.H F = T'.H F := by
  have hQ : T.Q F = T'.Q F := by
    funext x
    rcases x with z | w
    · change T.χ z • (T.Γ z).comp (F (Sum.inl z)) = T'.χ z • (T'.Γ z).comp (F (Sum.inl z))
      by_cases h : T.χ z = 0
      · rw [← hc, h, zero_smul, zero_smul]
      · rw [hΓ z h, hc]
    · rfl
  funext z
  change (1 - T.χ z ^ 2) • (T.M z).comp (F (Sum.inl z)) +
    T.χ z • (T.K z).comp (p1bu1Glu a (T.Q F) z) = (1 - T'.χ z ^ 2) • (T'.M z).comp (F (Sum.inl z)) +
    T'.χ z • (T'.K z).comp (p1bu1Glu a (T'.Q F) z)
  rw [hQ, hM, hK, hc]

/-- The splitting depends on `Γ⁻¹` only where `χ ≠ 0`. -/
lemma p1ht_gen_B (hM : T.Mi = T'.Mi) (hK : T.Ki = T'.Ki)
    (hΓ : ∀ z, T.χ z ≠ 0 → T.Γi z = T'.Γi z) (g : Form E2 sphere3) : T.B g = T'.B g := by
  funext x
  rcases x with z | w
  · by_cases h : T.χ z = 1
    · have h' : T'.χ z = 1 := by rw [← hc]; exact h
      rw [T.B_inl_of_eq h, T'.B_inl_of_eq h', hΓ z (by rw [h]; exact one_ne_zero), hK]
    · have h' : T'.χ z ≠ 1 := by rw [← hc]; exact h
      rw [T.B_inl_of_ne h, T'.B_inl_of_ne h', hM]
  · rw [T.B_inr, T'.B_inr, hK]

end Gen

section Glu

variable {a : ℂ} (ha : a ∈ t4kΛ) (η : Section E2 twoSpheres)

local notation "WW" => p1NPre p1NLoc η
local notation "MM" => p1bu1M η
local notation "MI" => fun z => Ring.inverse (p1bu1M η z)
local notation "TR" => p1bu1TrN ha η (p1bu1_hU η)

lemma p1ht_W_inl (z : S2) : p1NPre p1NLoc η (Sum.inl z) = p1NLoc.ex ⟨z, η (Sum.inl z)⟩ := rfl

/-- The transport in the chart at `e₂`. -/
lemma p1ht_M_chart {z : S2} (hz : 1 / 2 ≤ p1nsHt z) :
    WW (Sum.inl z) ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source ∧ p1bu1M η z =
      (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (WW (Sum.inl z)) (WW (Sum.inl z))).comp
        (tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) z) := by
  constructor
  · rw [p1ht_W_inl, p1NLoc_chart (p1bu1_source hz) (p1ns_cen_eq hz)]
    exact s2_symm_mem_source _ _
  · exact nt_transport_chart (L := p1NLoc) (Eventually.of_forall fun v =>
      ⟨p1bu1_source hz, p1NLoc_chart (p1bu1_source hz) (p1ns_cen_eq hz) v⟩)

lemma p1ht_Fr : P1byFr WW MM MI where
  l z := Ring.mul_inverse_cancel _ (p1bu1_hU η z)
  r z := Ring.inverse_mul_cancel _ (p1bu1_hU η z)
  src _ hz := (p1ht_M_chart η hz).1

local notation "TT" => p1byTr ha (p1ht_Fr η)

lemma p1ht_Tr_G {z : S2} (hz : 1 / 2 ≤ p1nsHt z) : (TT).Γ z = (TR).Γ z := by
  change (tangentCoordChange 𝓘(ℝ, E2) (WW (Sum.inl z)) (pt 2 : S2) (WW (Sum.inl z))).comp
    (p1bu1M η z) = tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) z
  rw [(p1ht_M_chart η hz).2]
  exact ContinuousLinearMap.ext fun w => s2_tcc_inv' _ _ (p1ht_M_chart η hz).1 _

lemma p1ht_Tr_Gi {z : S2} (hz : 1 / 2 ≤ p1nsHt z) : (TT).Γi z = (TR).Γi z := by
  change (Ring.inverse (p1bu1M η z)).comp (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
    (WW (Sum.inl z)) (WW (Sum.inl z))) = tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) z z
  have h := (p1ht_M_chart η hz).2
  have h1 : (p1bu1M η z).comp (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) z z) =
      tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (WW (Sum.inl z)) (WW (Sum.inl z)) := by
    rw [h]
    exact ContinuousLinearMap.ext fun w => congrArg _ (s2_tcc_inv' _ _ (p1bu1_source hz) w)
  rw [← h1, ← ContinuousLinearMap.comp_assoc]
  exact ContinuousLinearMap.ext fun w =>
    congrArg (fun K : E2 →L[ℝ] E2 => K (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) z z w))
      (Ring.inverse_mul_cancel _ (p1bu1_hU η z))

lemma p1ht_Tr_H (F : Form E2 twoSpheres) : (TT).H F = (TR).H F :=
  p1ht_gen_H (TT) (TR) rfl rfl rfl
    (fun z h => p1ht_Tr_G ha η (by linarith [p1bu1Chi_ht (y := z) h])) F

lemma p1ht_Tr_B (g : Form E2 sphere3) : (TT).B g = (TR).B g :=
  p1ht_gen_B (TT) (TR) rfl rfl rfl
    (fun z h => p1ht_Tr_Gi ha η (by linarith [p1bu1Chi_ht (y := z) h])) g

/-! ## 2. The class -/

/-- The two spheres of `sphTree2.X`. -/
def p1htTc (w : Bool) : S2 → sphTree2.X.S := p1wiTc w

lemma p1htTc_comps : P1WiComps p1htTc := p1wiTc_comps

lemma p1htTc_J (w : Bool) (z : S2) : sphTree2.X.j.J (p1htTc w z) = jStdMap z := p1wiTc_J w z

lemma p1ht_tw {w : Bool} {z : S2} : p1htTc w z ∈ sphTree2.X.nodalPts ↔ z = pt 2 := by
  rw [p1nb_nodalPts]; exact p1wi_tw

lemma p1ht_fold_l : ntCentre2.fold ∘ p1htTc true = (id : S2 → S2) :=
  funext fun z => congrFun ntCentre2_fold (Sum.inl z)

lemma p1ht_fold_r : ntCentre2.fold ∘ p1htTc false = fun _ : S2 => (pt 2 : S2) :=
  funext fun z => congrFun ntCentre2_fold (Sum.inr z)

lemma p1ht_base_fold : P1WiBase (X := sphTree2.X) p1htTc ntCentre2.fold :=
  p1wi_base_smooth ntCentre2.contMDiff_fold.continuous fun w => by
    cases w
    · rw [p1ht_fold_r]; exact contMDiff_const
    · rw [p1ht_fold_l]; exact contMDiff_id

variable (hW : P1WiBase (X := sphTree2.X) p1htTc (p1NPre p1NLoc η))
  (hG : ∀ z, P1WiU (p1bu1G a η) z) {δ : ℝ} (hδ : 0 ≤ δ)

lemma p1ht_vq {n : Prop} (hn : ¬ n) {f : S2 → S2} {z : S2} (h : P1WiU f z) : P1WiVQ n f z :=
  ⟨fun h' => absurd h' hn, fun _ => h⟩

lemma p1ht_no {z : S2} : ¬ (False ∧ z = -pt 2 ∨ False ∧ z = pt 2) := by simp

include hW in
lemma p1ht_trs_W : P1WiTrs (X := sphTree2.X) p1htTc ntCentre2.fold (p1NPre p1NLoc η)
    fun y => p1NLoc.transport jStd (ntCentre2.fold y) (η y) :=
  p1wi_trs_N p1ht_base_fold hW η fun y => by
    rw [ntCentre2_fold]; rfl

include hW in
lemma p1ht_W_reg {z : S2} (hz : z ≠ pt 2) : P1WiU (fun y => WW (Sum.inl y)) z :=
  hW.reg true z fun h => hz (p1ht_tw.1 h)

include hW in
lemma p1ht_M_reg {z : S2} (hz : z ≠ pt 2) : P1WiL id (fun y => WW (Sum.inl y)) MM z := by
  have h := (p1ht_trs_W η hW).reg true z fun h => hz (p1ht_tw.1 h)
  rw [p1ht_fold_l] at h
  refine P1WiL.congr h (Eventually.of_forall fun y => ?_)
  change p1NLoc.transport jStd (ntCentre2.fold (Sum.inl y)) (η (Sum.inl y)) = _
  rw [ntCentre2_fold]
  rfl

include hW in
lemma p1ht_Mi_reg {z : S2} (hz : z ≠ pt 2) : P1WiL (fun y => WW (Sum.inl y)) id MI z :=
  P1WiL.inv (p1wi_hloc_id 3) (p1ht_W_reg η hW hz) (p1ht_M_reg η hW hz)
    (fun x => (p1ht_Fr η).r x) fun x => (p1ht_Fr η).l x

include hW hG hδ in
/-- **`H` keeps the class `(2, δ)`.** -/
theorem p1ht_class_H {F : Form E2 sphTree2.X} (h : P1WiClass sphTree2.X ntCentre2.fold δ F) (z : S2) :
    P1WiR (p1bu1G a η) ((TR).H F) z := by
  have hq := ((p1wi_class_Q p1htTc_comps p1htTc_J p1ht_base_fold hδ).1 h).2
  have h1 := p1wi_tr_H (v₁ := id) (N₁ := False) (N₂ := False) (δ := δ) ha (p1ht_Fr η)
    (fun z => p1ht_vq p1ht_no (hG z)) (fun z hz => p1ht_vq (by simp) (p1ht_W_reg η hW hz))
    (fun z hz => ⟨fun h => h.1.elim, fun _ => p1ht_M_reg η hW hz⟩) (F := F)
    (fun z hz => ((p1ht_fold_l ▸ hq true z : P1WiQ _ δ id _ z)).imp
      ⟨fun h => absurd (p1ht_tw.1 h) hz, fun h => h.1.elim⟩)
    (fun z hz => ((p1ht_fold_r ▸ hq false z : P1WiQ _ δ (fun _ => pt 2) _ z)).imp
      ⟨fun h => absurd (p1ht_tw.1 h) hz, fun h => h.1.elim⟩) z
  have e : (p1byTr ha (p1ht_Fr η)).H F = (TR).H F := p1ht_Tr_H ha η F
  rw [e] at h1
  exact h1.2 p1ht_no

include hW hG hδ in
/-- **`B` keeps the class `(2, δ)`.** -/
theorem p1ht_class_B {g : Form E2 sphere3} (h : ∀ z, P1WiR (p1bu1G a η) g z)
    (ha' : ∀ w z, p1htTc w z ∉ sphTree2.X.nodalPts →
      (jStdMap (ntCentre2.fold (p1htTc w z))).comp ((TR).B g (p1htTc w z)) =
        -(((TR).B g (p1htTc w z)).comp (jStdMap z))) :
    P1WiClass sphTree2.X ntCentre2.fold δ ((TR).B g) := by
  have h0 : ∀ z, P1WiQ (False ∧ z = -pt 2 ∨ False ∧ z = pt 2) δ (p1bu1G a η) g z := fun z =>
    ⟨fun h' => absurd h' p1ht_no, fun _ => h z⟩
  have h1 := p1wi_tr_B_inl (v₁ := id) (N₁ := False) (N₂ := False) ha (p1ht_Fr η) hδ
    (fun z => p1ht_vq p1ht_no (hG z)) (fun z hz => p1ht_vq (by simp) (p1ht_W_reg η hW hz))
    (fun z hz => ⟨fun h => h.1.elim, fun _ => p1ht_Mi_reg η hW hz⟩) h0
  have h2 := p1wi_tr_B_inr (N₁ := False) (N₂ := False) ha (p1ht_Fr η) hδ
    (fun z => p1ht_vq p1ht_no (hG z)) h0
  have e : (p1byTr ha (p1ht_Fr η)).B g = (TR).B g := p1ht_Tr_B ha η g
  rw [e] at h1 h2
  refine (p1wi_class_Q p1htTc_comps p1htTc_J p1ht_base_fold hδ).2 ⟨ha', fun w z => ?_⟩
  cases w
  · rw [p1ht_fold_r]
    exact (h2 z).imp ⟨fun h => p1ht_tw.2 (h.resolve_left fun h => h.1), fun h => Or.inr (p1ht_tw.1 h)⟩
  · rw [p1ht_fold_l]
    exact (h1 z).imp ⟨fun h => p1ht_tw.2 (h.resolve_left fun h => h.1), fun h => Or.inr (p1ht_tw.1 h)⟩

end Glu

/-- `(M_a⁻¹)^*(H F)` is anti-linear along the glued map for `F` anti-linear. -/
lemma p1ht_H_anti {a : ℂ} (ha : a ∈ t4kΛ) (η : Section E2 twoSpheres) (F : Form E2 sphTree2.X)
    (hF : ∀ y, F y ∈ sphTree2.X.antiLinearForms jStd (ntCentre2.fold y) y) (y : S2) :
    p1bz12Ps η p1bxId a ((p1bu1TrN ha η (p1bu1_hU η)).H F) y ∈
      sphere3.antiLinearForms jStd (p1bz12U a η p1bxId y) y := by
  let G' : Form E2 twoSpheres := F
  have ha' : ∀ y, (jStd.J (ntCentre2.fold y)).comp (F y) = -((F y).comp (sphTree2.X.j.J y)) :=
    fun y => ContinuousLinearMap.ext ((NodalSurface.mem_antiLinearForms ..).1 (hF y))
  have hj : P1Bu1Tr.jN jStd.J p1ncJ0 G' = -p1bz12Nj G' := by
    funext x
    rcases x with z | w
    · have h := ha' (Sum.inl z)
      rw [ntCentre2_fold] at h
      exact h
    · have h := ha' (Sum.inr w)
      rw [ntCentre2_fold] at h
      refine Eq.trans ?_ h
      exact ContinuousLinearMap.ext fun v => (p1ncg_j_pt _).symm
  have hH : ∀ z : S2, (jStd.J (p1bu1G a η z)).comp ((p1bu1TrN ha η (p1bu1_hU η)).H G' z) =
      -(((p1bu1TrN ha η (p1bu1_hU η)).H G' z).comp (jStd.J z)) := fun z => by
    have h := congrFun (p1bu1TrN_J ha η (p1bu1_hU η) G') z
    rw [hj, p1bz12_H_neg, p1bz12_H_j] at h
    exact h.symm
  exact p1bz12_alg (p1bz12_D_J (a := a) η p1bxId y) (hH ((t4kM a).symm y))
    (zr_holo_symm (X := sphere3) (p1bu1_holo_M a) y)

/-! ## 3. The fibre over `a ≠ 0` along the untwisted map -/

section Ne

/-- The components of `S²`. -/
abbrev p1htSc : Unit → S2 → sphere3.S := fun _ => id

lemma p1htSc_J (w : Unit) (z : S2) : sphere3.j.J (p1htSc w z) = jStdMap z := rfl

lemma p1ht_sph_nodal (z : S2) : z ∉ sphere3.nodalPts := by
  rintro ⟨q, hq, -⟩; exact absurd hq (notMem_empty q)

/-- The class on `S²`. -/
lemma p1ht_class_sph {u : S2 → S2} (hu : P1WiBase (X := sphere3) p1htSc u) {δ : ℝ} (hδ : 0 ≤ δ)
    {ζ : Form E2 sphere3} : P1WiClass sphere3 u δ ζ ↔
      (∀ z : S2, ζ z ∈ sphere3.antiLinearForms jStd (u z) z) ∧ ∀ z, P1WiR u ζ z := by
  rw [p1wi_class_Q p1wiComps_id p1htSc_J hu hδ]
  refine and_congr ⟨fun h z => ?_, fun h w z _ => ?_⟩ ⟨fun h z => ?_, fun h w z => ?_⟩
  · exact (NodalSurface.mem_antiLinearForms ..).2 fun v =>
      congrArg (fun K : E2 →L[ℝ] E2 => K v) (h () z (p1ht_sph_nodal z))
  · exact ContinuousLinearMap.ext ((NodalSurface.mem_antiLinearForms ..).1 (h z))
  · exact (h () z).2 (p1ht_sph_nodal z)
  · exact ⟨fun h' => absurd h' (p1ht_sph_nodal z), fun _ => h z⟩

variable (C : NTChart sphTree2 ntCentre2) {a : ℂ} (ha : a ∈ t4kΛ) (η : Section E2 twoSpheres)

local notation "TR" => p1bu1TrN ha η (p1bu1_hU η)
local notation "UU" => p1bz12U a η p1bxId

lemma p1ht_Pl_eq (ζ : Form E2 sphere3) : p1bz12Pl η p1bxId a ζ = zwPull (t4kM a) ζ :=
  funext fun z => ContinuousLinearMap.ext fun _ => p1ht_Di_id η (a := a) (t4kM a z) _

lemma p1ht_Ps_eq (h : Form E2 sphere3) : p1bz12Ps η p1bxId a h = zwPull (t4kM a).symm h := by
  have e := congrArg (zwPull (t4kM a).symm) (p1bz12_Pl_Ps (a := a) η p1bxId h)
  rw [p1ht_Pl_eq] at e
  rw [← e]
  have h1 := p1bu1_pull_pull_symm (t4kM a).symm (p1bz12Ps η p1bxId a h)
  exact h1.symm

lemma p1ht_UU_M : UU ∘ (t4kM a : S2 → S2) = p1bu1G a η :=
  funext fun z => congrArg (p1bu1G a η) ((t4kM a).left_inv z)

variable (hW : P1WiBase (X := sphTree2.X) p1htTc (p1NPre p1NLoc η))
  (hU : P1WiBase (X := sphere3) p1htSc (p1bz12U a η p1bxId))

include hU in
lemma p1ht_G_reg (z : S2) : P1WiU (p1bu1G a η) z := by
  have h : P1WiU (UU) (t4kM a z) := hU.reg () (t4kM a z) (p1ht_sph_nodal _)
  have h1 := p1wi_hloc_diffeo (t4kM a) h
  have e : (fun y : S2 => ((UU) y : E3)) ∘ (t4kM a : S2 → S2) = fun y => (p1bu1G a η y : E3) :=
    funext fun y => congrArg Subtype.val (congrFun (p1ht_UU_M η) y)
  exact p1wi_hloc_congr h1 (Eventually.of_forall fun y => congrFun e y)

variable {L : Type 1} [AddCommGroup L] [Module ℝ L] {g₀ : L} {J : L → L}

include hW hU in
/-- **Over `a ≠ 0` the space `{v | ρ_a v = v}` is the space of the forms of class `(2, δ₀)`** along
the untwisted map. -/
theorem p1ht_at_ne (h1 : ∀ o, C.A.s0 o = 1) (hs : ‖a‖ < ntSpA1 C)
    (rd : L →ₗ[ℝ] (ntFib C) 0) (hfix : ∀ v, p1b3Rho C (fun _ => a) 0 (rd v) = rd v)
    (hrd : ∀ w, p1b3Rho C (fun _ => a) 0 w = w → ∃ v, rd v = w) :
    P1WiAt sphere3 (UU) (C.δ 0) fun v ζ =>
      (∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd ((UU) y) y) ∧
      IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        ((TR).B (p1bz12Pl η p1bxId a ζ) : Form E2 sphTree2.X) (rd v).1 := by
  have hG := p1ht_G_reg η hU
  have hK := p1htTc_comps
  have hKJ := p1htTc_J
  have hF := p1ht_base_fold
  have hA := p1wi_atl_tree C
  have hc := fun {ζ} => p1ht_class_sph (ζ := ζ) hU C.h0
  -- the two maps keep the class
  have hB : ∀ {ζ : Form E2 sphere3}, P1WiClass sphere3 (UU) (C.δ 0) ζ →
      P1WiClass sphTree2.X ntCentre2.fold (C.δ 0) ((TR).B (p1bz12Pl η p1bxId a ζ)) := fun {ζ} h => by
    have h2 := hc.1 h
    refine p1ht_class_B ha η hW hG C.h0 (fun z => ?_) fun w z hz => ?_
    · rw [p1ht_Pl_eq, ← p1ht_UU_M η]
      exact P1WiR.pull (t4kM a) (h2.2 (t4kM a z))
    · have h3 := p1bx_B_anti ha η (p1bu1_hU η) (p1ht_Pl_anti η h2.1) (p1htTc w z)
        ((p1wi_off_iff _).2 hz)
      rw [NodalSurface.mem_antiLinearForms, p1htTc_J] at h3
      exact ContinuousLinearMap.ext h3
  have hH : ∀ {F : Form E2 sphTree2.X}, P1WiClass sphTree2.X ntCentre2.fold (C.δ 0) F →
      (∀ y : S2, p1bz12Ps η p1bxId a ((TR).H F) y ∈
        sphere3.antiLinearForms jStd ((UU) y) y) →
      P1WiClass sphere3 (UU) (C.δ 0) (p1bz12Ps η p1bxId a ((TR).H F)) := fun {F} h h' => by
    refine hc.2 ⟨h', fun z => ?_⟩
    rw [p1ht_Ps_eq]
    exact P1WiR.pull (t4kM a).symm (u := p1bu1G a η) (p1ht_class_H ha η hW hG C.h0 h _)
  have hPa : ∀ ζ ζ' : Form E2 sphere3, (TR).B (p1bz12Pl η p1bxId a (ζ + ζ')) =
      (TR).B (p1bz12Pl η p1bxId a ζ) + (TR).B (p1bz12Pl η p1bxId a ζ') := fun ζ ζ' => by
    rw [p1ht_Pl_eq, p1ht_Pl_eq, p1ht_Pl_eq]; exact p1wi_B_pull_add _ _ _ _
  have hPs : ∀ (r : ℝ) (ζ : Form E2 sphere3), (TR).B (p1bz12Pl η p1bxId a (r • ζ)) =
      r • (TR).B (p1bz12Pl η p1bxId a ζ) := fun r ζ => by
    rw [p1ht_Pl_eq, p1ht_Pl_eq]; exact p1wi_B_pull_smul _ _ _ _
  have hanti : ∀ {ζ : Form E2 sphere3}, P1WiClass sphere3 (UU) (C.δ 0) ζ →
      ∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd ((UU) y) y := fun h => (hc.1 h).1
  refine ⟨fun h h' => p1wi_class_add p1wiComps_id p1htSc_J hU C.h0 h h', fun r _ h =>
    p1wi_class_smul p1wiComps_id p1htSc_J hU C.h0 r h, fun v => ?_, fun ζ h => ?_,
    fun {v ζ ζ'} h h' hv hv' => ?_, fun {v w ζ ζ'} h h' hv hw => ?_, fun r {v ζ} h hv => ?_⟩
  · obtain ⟨F, e1, e2⟩ := p1wi_fib_to (h0 := C.h0) (hmono := C.hmono) hK hKJ hF hA (rd v).2
    have h2 := p1ht_H_anti ha η F e1.anti_all
    refine ⟨_, hH e1 h2, h2, ?_⟩
    rw [p1bz12_Pl_Ps]
    have h := p1bz11_BH_rep ha η (p1bu1_hU η) C h1 hs (F := F) e2
    rwa [hfix v] at h
  · obtain ⟨w, hw, hr⟩ := p1wi_fib_from (h0 := C.h0) (hmono := C.hmono) hK hKJ hF hA (hB h)
    have e2 : p1b3Rho C (fun _ => a) 0 ⟨w, hw⟩ = ⟨w, hw⟩ := by
      have h3 := p1bz11_BH_rep ha η (p1bu1_hU η) C h1 hs (w := ⟨w, hw⟩) hr
      rw [P1Bu1Tr.HB (TR) ha] at h3
      exact Subtype.ext (h3.unique hr)
    obtain ⟨v, hv⟩ := hrd _ e2
    exact ⟨v, hanti h, by rw [hv]; exact hr⟩
  · have e := p1wi_fib_inj (h0 := C.h0) (hmono := C.hmono) hK hKJ hF hA (hB h) (hB h') hv.2 hv'.2
    have e' := congrArg (TR).H e
    rw [P1Bu1Tr.HB (TR) ha, P1Bu1Tr.HB (TR) ha, p1ht_Pl_eq, p1ht_Pl_eq] at e'
    have e3 := congrArg (zwPull (t4kM a).symm) e'
    exact (p1bu1_pull_pull_symm (t4kM a).symm ζ).symm.trans
      (e3.trans (p1bu1_pull_pull_symm (t4kM a).symm ζ'))
  · refine ⟨hanti (p1wi_class_add p1wiComps_id p1htSc_J hU C.h0 h h'), ?_⟩
    rw [hPa, map_add]
    exact hv.2.add hw.2
  · refine ⟨hanti (p1wi_class_smul p1wiComps_id p1htSc_J hU C.h0 r h), ?_⟩
    rw [hPs, map_smul]
    exact hv.2.smul r

end Ne

/-! ## 4. The fibres over the chart -/

section Eq

variable {L : Type 1} [AddCommGroup L] [Module ℝ L] {g₀ : L} {J : L → L}

lemma p1ht_at_mapEq {m : ℕ} {X : NodalSurface m} {u u' : X.S → S2} (P : P1htReal L g₀ J X u)
    (h : u = u') {δ : ℝ} (H : P1WiAt X u δ P.Rep) : P1WiAt X u' δ (P.mapEq h).Rep := by
  subst h; exact H

lemma p1ht_at_objEq {m n : ℕ} {d : ℝ} {α α' : StableMap omS2 m n d}
    (P : P1htReal L g₀ J α.dom α.u) (h : α = α') {δ : ℝ} (H : P1WiAt α.dom α.u δ P.Rep) :
    P1WiAt α'.dom α'.u δ (P.objEq h).Rep := by
  subst h; exact H

end Eq

section Chart

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {D : P1hfDat}
  (F : P1htFit (A := A) δ D.r) (hO : P1hfOK hA δ h0 hmono hD D)

local notation "ΦN" => p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam F.C)
local notation "OO" => p1hfO hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff D
local notation "ηη" => p1NEta hA δ h0 hmono hD

/-- The reading of the fibre as a linear map. -/
def p1htRdL (x : OO) : P1htL F x →ₗ[ℝ] (ntFib F.C) 0 where
  toFun v := v.1.down
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma p1htRdL_surj (x : OO) (w : (ntFib F.C) 0) (hw : p1b3Rho F.C (fun _ => x.1.1) 0 w = w) :
    ∃ v, p1htRdL F x v = w := ⟨⟨ULift.up w, (p1f_mem_LU (ΦN)).2 hw⟩, rfl⟩

lemma p1ht_two_nodal (x : S22) : x ∈ sphTree2.X.nodalPts ↔ x ∈ twoSpheres.nodalPts := by
  rw [p1nb_nodalPts]; exact Iff.rfl

lemma p1ht_base_two {d : ℝ} (hd : 0 ≤ d) {u : S22 → S2} (hr : P1NReg0 d u) :
    P1WiBase (X := sphTree2.X) p1htTc u :=
  p1wi_base_of (X := sphTree2.X) p1htTc_comps p1htTc_J hr.continuous hd
    (fun x hx => hr.nodal x ((p1ht_two_nodal x).1 hx))
    fun x hx => hr.regular x fun hx' => hx ((p1ht_two_nodal x).2 hx')

include hO in
omit F in
/-- The untwisted map is regular. -/
lemma p1ht_reg0 (x : OO) : P1NReg0 (δ 0) (p1NPre p1NLoc (ηη x.1.2)) := by
  obtain ⟨_, _, _, hR⟩ := hO
  have h := (hR.rad.zero x.1.2 (p1hf_norm_lt x)).1
  rwa [p1hf_map0_std] at h

omit F in
/-- The twist of the nodal domain is admissible. -/
lemma p1ht_adm0 (T : P1hdTw twoSpheres) {ι : Type} {c : ι → S2 → sphTree2.X.S}
    (hc : ∀ w, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (c w)) : P1htAdm (X := sphTree2.X) c T.c where
  smooth w := ContMDiff.comp (I' := 𝓘(ℝ, E2)) (g := T.c) (f := c w) T.smooth (hc w)
  const x hx := by
    obtain ⟨p, hp, hxp⟩ := (p1ht_two_nodal x).1 hx
    obtain ⟨c₀, h⟩ := T.const p hp
    exact ⟨c₀, h x hxp⟩

/-- **The fibre over `(0, η)`.** -/
theorem p1ht_at_zero (x : OO) (ha0 : x.1.1 = 0) :
    P1WiAt (p1hfObj hO x).dom (p1hfObj hO x).u (δ 0) (p1htAt F hO x).Rep := by
  have e : p1htAt F hO x = p1htAtZero F hO x ha0 := dif_pos ha0
  rw [e]
  refine p1ht_at_objEq _ _ ?_
  set η : Section E2 sphTree2.X := ntKEta F.C (p1htι hA h0 hmono hD F 0 x.1.2) with hη
  have H := p1ht_hyp F x
  have hu : p1NPre p1NLoc (ηη x.1.2) = ntExp ntCentre2 F.C.L η :=
    ((ntbg_exp_two F.C η).trans (by rw [hη, p1ht_kEta F, F.hL])).symm
  have hB : P1WiBase (X := sphTree2.X) (NTSph.comp sphTree2.k) (ntExp ntCentre2 F.C.L η) :=
    hu ▸ p1wi_base_two h0 (p1ht_reg0 hO x)
  have hs : Surjective (p1htRdL F x) := fun w => p1htRdL_surj F x w (by
    rw [ha0]; exact (ΦN).zero w)
  have hJ := NTSph.ntJ_comp sphTree2.k
  have hT : P1WiTrs (X := sphTree2.X) (NTSph.comp sphTree2.k) ntCentre2.fold
      (ntExp ntCentre2 F.C.L η) fun y => F.C.L.transport jStd (ntCentre2.fold y) (η y) := by
    have h2 := p1wi_trs_N (p1wi_base_fold (c := ntCentre2)) hB η fun y => by
      change F.C.L.ex ⟨ntCentre2.fold y, η y⟩ = _; rw [F.hL]
    rw [F.hL] at h2 ⊢; exact h2
  have h2 := p1wi_at_val (h0 := F.C.h0) (hmono := F.C.hmono) (p1wiComps_comp sphTree2.k) hJ
    p1wi_base_fold hB (p1wi_atl_tree F.C) (fun z => Ring.mul_inverse_cancel _ (H.unit z))
    (fun z => Ring.inverse_mul_cancel _ (H.unit z))
    (fun z => F.C.L.transport_comp_J jStd (ntCentre2.fold z) (η z)) hT
    ((fibreSpace jStd F.C.ntAtlas F.C.δ F.C.h0 F.C.hmono).subtype.comp (p1htRdL F x)) fun v =>
      ⟨fun hv => (hs ⟨v, hv⟩).imp fun l hl => congrArg Subtype.val hl,
        fun ⟨l, hl⟩ => hl ▸ (p1htRdL F x l).2⟩
  have h3 := p1ht_at_act (X := sphTree2.X) (p1wiComps_comp sphTree2.k)
    (p1ht_adm0 D.A fun w => NTSph.contMDiff_comp sphTree2.k w) hJ hB F.C.h0 h2
  have h4 : P1WiAt sphTree2.X (p1hfMap0 D.A (ηη x.1.2)) (F.C.δ 0)
      ((p1htAtTree F hO x ha0).mapEq (p1ht_map0 F x)).Rep := p1ht_at_mapEq _ _ h3
  have hd : F.C.δ 0 = δ 0 := (congrFun F.hδe 0).symm
  rw [hd] at h4
  exact p1wi_at_set (X := twoSpheres) _ _ _ (p1wi_at_two h4)

/-- **The fibre over `(a, η)`, `a ≠ 0`.** -/
theorem p1ht_at_nonzero (x : OO) (ha0 : x.1.1 ≠ 0) :
    P1WiAt (p1hfObj hO x).dom (p1hfObj hO x).u (δ 0) (p1htAt F hO x).Rep := by
  have e : p1htAt F hO x = p1htAtNe F hO x ha0 := dif_neg ha0
  rw [e]
  refine p1ht_at_objEq _ _ ?_
  have ha := p1ht_a_mem x ha0
  obtain ⟨hfl, hR⟩ := p1ht_thin hO x ha0
  have hV : P1WiBase (X := sphere3) p1htSc (p1hfMapSa D.A stdCutoff x.1.1 (ηη x.1.2)) := by
    have h := p1wi_base_of_stable h0 (α := p1hfObjSa hO x ha0) (c := fun _ : Unit => (id : S2 → S2))
      p1wiComps_id fun _ _ => rfl
    exact ⟨h.cont, h.reg, h.node⟩
  have hκ : P1htAdm (X := sphere3) p1htSc (p1htCc D.A x.1.1) :=
    ⟨fun _ y => p1htCc_smooth hfl hR y, fun y hy => absurd hy (p1ht_sph_nodal y)⟩
  have hU : P1WiBase (X := sphere3) p1htSc (p1bz12U x.1.1 (ηη x.1.2) p1bxId) := by
    have h := p1ht_base_inv p1wiComps_id hκ hV
    have e1 : (fun y : S2 => p1MobInv (p1htCc D.A x.1.1 y)
        (p1hfMapSa D.A stdCutoff x.1.1 (ηη x.1.2) y)) = p1bz12U x.1.1 (ηη x.1.2) p1bxId := by
      rw [← p1ht_mapSa x ha0]
      exact funext fun y => p1MobInv_p1Mob _ _
    exact e1 ▸ h
  have h2 := p1ht_at_ne F.C ha (ηη x.1.2) (p1ht_base_two h0 (p1ht_reg0 hO x)) hU F.hs0
    (p1ht_a_lt F x) (p1htRdL F x) (p1htRd_fix F x) (p1htRdL_surj F x)
  have h3 := p1ht_at_act p1wiComps_id hκ p1htSc_J hU F.C.h0 h2
  have h4 : P1WiAt sphere3 (p1hfMapSa D.A stdCutoff x.1.1 (ηη x.1.2)) (F.C.δ 0)
      (p1htAtMap F hO x ha0).Rep := p1ht_at_mapEq (X := sphere3) _ _ h3
  have hd : F.C.δ 0 = δ 0 := (congrFun F.hδe 0).symm
  rw [hd] at h4
  exact P1WiBij.congr (V := Form E2 sphere3) h4 (fun _ =>
    ⟨fun h => ⟨h.anti, h.reg, h.cont, h.node, h.zero⟩,
      fun h => ⟨h.anti, h.reg, h.cont, h.node, h.zero⟩⟩) fun _ _ => Iff.rfl

/-- **The fibre over every point of the chart is, by `p1htAt`, the space of the `(0,1)`-forms of
class `(2, δ₀)` along the map of the object.** -/
theorem p1ht_at_class (x : OO) :
    P1WiAt (p1hfObj hO x).dom (p1hfObj hO x).u (δ 0) (p1htAt F hO x).Rep := by
  by_cases ha0 : x.1.1 = 0
  · exact p1ht_at_zero F hO x ha0
  · exact p1ht_at_nonzero F hO x ha0

end Chart

end GWMemoir
