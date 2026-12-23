import GWMemoir.P1Hm8
import GWMemoir.P1WId1
import GWMemoir.P1Zb14

/-!
# The strong bundle over the space `Z` of all stable maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.6, 1.8, 1.10 and
1.11, for the category `p1hmZCat` of all stable maps of genus `0` with three marked points and class
`[ℙ¹]`, from a family of charts with bundle data and any index type.

* **`P1hmZH Φ A n`**: the conditions on the family `Φ` and the bundle data `A`: trivial groups,
  second countable domains, countably many charts cover, the comparison `P1zbLoc` of all pairs of
  bundle charts, the closure condition, and `P1hmBd.Ok` for every chart;
* `P1hmZH.loc`: the local transition property follows; `P1hmZH.exists_shr`: there is a locally
  finite shrinking `S`;
* `p1hmZH_seq`: a family with an index type in any universe is replaced by a sequence of its
  charts;
* `p1hmZA`, `p1hmZA_ok`, `p1hmZA_loc`: the bundle data on the shrunk charts and their conditions;
* **`p1hmZW`**, **`p1hmZDbar`**: the strong bundle `W → Z` and the sc-Fredholm section `∂̄_J`;
  **`p1hmZ_bundle`**: `∂Z = ∅`, bump functions and sc-smooth evaluation maps;
  **`p1hmZ_index`**: the index is `n`;
* `p1hmUA`, **`p1hmU_witness`**: the conditions hold together, with `n = 6`, for the charts of two
  families `X`, `Y` below one size; **`p1hmZH_exists`**: there is such a family, and a locally
  finite shrinking of it.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff
open Set Function Topology
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ## 1. The conditions on a family with bundle data -/

section Hyp

variable {d : ℝ} {ι κ : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}

/-- **The conditions on a family of charts with bundle data**, with any index type. -/
structure P1hmZH (Φ : κ → (t4gCat Ob haut).Uniformizer) (A : ∀ i, P1hmBd (Φ i)) (n : ℤ) :
    Prop where
  hG : ∀ i, Subsingleton (Φ i).G
  hSC : ∀ i, SecondCountableTopology (Φ i).O
  hct : P1hmCount Φ
  hcl : P1hmClosed Φ
  ok : ∀ i, (A i).Ok n
  hAL : ∀ i j, P1zbLoc (A i).toB (A j).toB

variable {Φ : κ → (t4gCat Ob haut).Uniformizer} {A : ∀ i, P1hmBd (Φ i)} {n : ℤ}

namespace P1hmZH

variable (h : P1hmZH Φ A n)
include h

/-- **The local transition property** is the base part of the comparison of the bundle charts. -/
theorem loc : P1hmLoc Φ := fun i j => p1hm_localTrans_iff.2 fun q q' e => by
  obtain ⟨V, τ, g, h1, h2, h3, h4, h5⟩ := (h.hAL i j q q' e).base
  exact ⟨V, τ, g, h1, h2, h3, h4, h5⟩

theorem metrizable : @TopologicalSpace.MetrizableSpace _ (p1hmTop Φ) :=
  p1hm_metrizable h.hG h.loc h.hSC h.hct h.hcl

/-- **There is a locally finite shrinking.** -/
theorem exists_shr : Nonempty (P1hmShr Φ) := p1hm_exists_shr h.hG h.loc h.hct.cov h.metrizable

end P1hmZH

/-- **A family with any index type and bundle data is replaced by a sequence of its charts**, with
the same topology. -/
theorem p1hmZH_seq {κ' : Type*} [Nonempty κ'] {Φ' : κ' → (t4gCat Ob haut).Uniformizer}
    {A' : ∀ i, P1hmBd (Φ' i)} (hG : ∀ i, Subsingleton (Φ' i).G)
    (hSC : ∀ i, SecondCountableTopology (Φ' i).O) (hct : P1hmCount Φ') (hcl : P1hmClosed Φ')
    (ok : ∀ i, (A' i).Ok n) (hAL : ∀ i j, P1zbLoc (A' i).toB (A' j).toB) :
    ∃ e : ℕ → κ', P1hmZH (fun k => Φ' (e k)) (fun k => A' (e k)) n ∧
      p1hmTop (fun k => Φ' (e k)) = p1hmTop Φ' := by
  have hL : P1hmLoc Φ' := fun i j => p1hm_localTrans_iff.2 fun q q' e => by
    obtain ⟨V, τ, g, h1, h2, h3, h4, h5⟩ := (hAL i j q q' e).base
    exact ⟨V, τ, g, h1, h2, h3, h4, h5⟩
  obtain ⟨e, h1, -, h3, h4⟩ := p1hm_exists_seq hct hL hcl
  exact ⟨e, ⟨fun _ => hG _, fun _ => hSC _, h1, h3, fun _ => ok _, fun _ _ => hAL _ _⟩, h4⟩

/-! ## 2. The shrunk family -/

variable (h : P1hmZH Φ A n) (S : P1hmShr Φ)

/-- The bundle data on the shrunk charts, on the category of their images. -/
def p1hmZA (i : S.Idx) : P1hmBd (p1hmEP (S.fam h.hG) i) :=
  P1hmBd.ex (Φ := S.fam h.hG) ((A i.1).restr (S.V i.1) (S.isOpen i.1) (h.hG i.1))

theorem p1hmZA_ok (i : S.Idx) : (p1hmZA h S i).Ok n :=
  P1hmBd.ex_ok (Φ := S.fam h.hG) (P1hmBd.restr_ok (S.V i.1) (S.isOpen i.1) (h.hG i.1) (h.ok i.1))

theorem p1hmZA_loc (i j : S.Idx) : P1zbLoc (p1hmZA h S i).toB (p1hmZA h S j).toB :=
  p1hmBR_loc (A := (A i.1).toB) (B := (A j.1).toB) (S.V i.1) (S.isOpen i.1) (S.V j.1)
    (S.isOpen j.1) (h.ok i.1).good (h.ok j.1).good (h.hAL i.1 j.1)

theorem p1hmZ_ne (i : S.Idx) : Nonempty (p1hmEx (S.fam h.hG) i).O :=
  inferInstanceAs (Nonempty (S.V i.1))

theorem p1hmZ_313 : Theorem_3_13 (t4gUC _ (p1hmObR_haut (S.fam h.hG)) (p1hmObR_fin _) (p1hmEx _))
    (t4gCS _ _ _ _) := p1hmEP_theorem_3_13 (S.hG' h.hG) (S.hL h.hG h.loc)

theorem p1hmZ_322 (T) : Theorem_3_22
    (t4gUC _ (p1hmObR_haut (S.fam h.hG)) (p1hmObR_fin _) (p1hmEx _)) T :=
  p1hmEP_theorem_3_22 (S.hG' h.hG) (S.hL h.hG h.loc) (S.hSC h.hG h.hSC)
    (S.count h.hG h.loc h.hSC h.hct) (S.closed h.hG h.loc h.hct h.hcl) T

theorem p1hmZ_16 (T) : Theorem_1_6_sc
    (t4gUC _ (p1hmObR_haut (S.fam h.hG)) (p1hmObR_fin _) (p1hmEx _)) T (p1hmEP_hB _) :=
  p1hmEP_sc (S.hG' h.hG) (S.hL h.hG h.loc) (S.hSC h.hG h.hSC) (S.count h.hG h.loc h.hSC h.hct) T

end Hyp

section Bundle

variable {d : ℝ} {ι κ : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {Φ : κ → (t4gCat Ob haut).Uniformizer} {A : ∀ i, P1hmBd (Φ i)} {n : ℕ}
  (h : P1hmZH Φ A n) (S : P1hmShr Φ)

/-- **The strong bundle `W → Z`** (memoir Theorem 1.10) over the shrunk charts. -/
abbrev p1hmZW := p1hmW (p1hmEP_obj (S.fam h.hG)) (S.hG' h.hG) (p1hmZ_ne h S) (p1hmEP_hB _)
  (p1hmZ_313 h S) (p1hmEP_pointFinite (S.pf h.hG)) (p1hmZ_322 h S _) (p1hmZ_16 h S _)
  (p1hmZA_ok h S) (p1hmZA_loc h S)

/-- **The sc-Fredholm section `∂̄_J` of `W → Z`** (memoir Theorem 1.11). -/
abbrev p1hmZDbar (k' : ℕ) (δ' : ℝ) : FredholmSection (p1hmZW h S) :=
  p1hmDbar (p1hmEP_obj (S.fam h.hG)) (S.hG' h.hG) (p1hmZ_ne h S) (p1hmEP_hB _)
    (p1hmZ_313 h S) (p1hmEP_pointFinite (S.pf h.hG)) (p1hmZ_322 h S _) (p1hmZ_16 h S _)
    (p1hmZA_ok h S) (p1hmZA_loc h S) k' δ'

/-- **`∂Z = ∅`, bump functions and sc-smooth evaluation maps** on the polyfold `Z`. -/
theorem p1hmZ_bundle : (p1hmZW h S).polyfold.boundary = ∅ ∧
    (p1hmZW h S).polyfold.AdmitsBumpFunctions ∧
    Evaluation_ScSmooth E2 S2 (p1hmEP_hB _) (p1hmZ_313 h S) t4g_csClosed
      (p1hmEP_pointFinite (S.pf h.hG)) (p1hmZ_322 h S _) (p1hmZ_16 h S _)
      (subLabel (⋃ i, p1hmObR (S.fam h.hG) i) (t4gOb_finite _ (p1hmObR_haut _))) :=
  have k := p1hm_bundle (p1hmEP_obj (S.fam h.hG)) (S.hG' h.hG) (p1hmZ_ne h S) (p1hmEP_hB _)
    (p1hmZ_313 h S) (p1hmEP_pointFinite (S.pf h.hG)) (p1hmZ_322 h S _) (p1hmZ_16 h S _)
    (p1hmZA_ok h S) (p1hmZA_loc h S) 2 d
  ⟨k.1, k.2.1, k.2.2.1⟩

/-- **The index of `∂̄_J` is `n`** (memoir Theorem 4.6), for every orientation of the section of
the model. -/
theorem p1hmZ_index (k' : ℕ) (δ' : ℝ) :
    P1hmIndex (p1hmEP_obj (S.fam h.hG)) (S.hG' h.hG) (p1hmZ_ne h S) (p1hmEP_hB _)
      (p1hmZ_313 h S) (p1hmEP_pointFinite (S.pf h.hG)) (p1hmZ_322 h S _) (p1hmZ_16 h S _)
      (p1hmZA_ok h S) (p1hmZA_loc h S) k' δ' :=
  (p1hm_bundle (p1hmEP_obj (S.fam h.hG)) (S.hG' h.hG) (p1hmZ_ne h S) (p1hmEP_hB _)
    (p1hmZ_313 h S) (p1hmEP_pointFinite (S.pf h.hG)) (p1hmZ_322 h S _) (p1hmZ_16 h S _)
    (p1hmZA_ok h S) (p1hmZA_loc h S) k' δ').2.2.2.2

end Bundle

/-! ## 3. The conditions hold together -/

section Wit

variable {σ : P1zbSz} {ρ : P1zfRho} (S : P1zbSys σ ρ) {X Y : P1zbFam}
  (hX : P1zbAdm σ X) (hY : P1zbAdm σ Y) (HX : P1zbIn X) (HY : P1zbIn Y)

/-- The bundle data on the charts of `Z_{X,Y}`. -/
def p1hmUA (i : P1zfUIdx X.toP1zfPack Y.toP1zfPack) :
    P1hmBd (p1zfUPsi X.toP1zfPack Y.toP1zfPack i) where
  F := p1zbUF HX HY i
  D := p1zbUD (S.adm hX) (S.adm hY) HX HY i
  Rep := p1zbURep (S.adm hX) (S.adm hY) HX HY i
  g := p1zbUG (S.adm hX) (S.adm hY) HX HY i

theorem p1hmUA_ok : ∀ i, (p1hmUA S hX hY HX HY i).Ok 6 := fun i =>
  { good := p1zbUU_good (S.adm hX) (S.adm hY) HX HY i
    rep := p1zbUG_rep (S.adm hX) (S.adm hY) HX HY i
    h47 := p1zbU_h47 S hX hY HX HY i
    hch := p1zbU_hch S hX hY HX HY i
    hfi := match i with
      | .inl i => (p1gbAll_chartCR (p1zbNd X HX)).hfi i
      | .inr i => (p1gbAll_chartCR (p1zbNd Y HY)).hfi i
    hz0 := p1zbU_hz0 S hX hY HX HY i
    hz1 := p1zbU_hz1 S hX hY HX HY i
    chart := p1zbU_chartGood S hX hY i
    ev := match i with
      | .inl i => p1zf_ev_chart X.F i
      | .inr i => p1zf_ev_chart Y.F i }

/-- **The conditions on a family with bundle data hold together**, with `n = 6`. -/
theorem p1hmU_witness :
    P1hmZH (p1zfUPsi X.toP1zfPack Y.toP1zfPack) (p1hmUA S hX hY HX HY) 6 :=
  have w := p1hm_witness (S.adm hX) (S.adm hY)
  ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.2.1, p1hmUA_ok S hX hY HX HY, p1zbUU_loc S hX hY HX HY⟩

end Wit

/-- **There is a family with bundle data which satisfies all conditions**, and a locally finite
shrinking of it. -/
theorem p1hmZH_exists : ∃ (X : P1zbFam)
    (A : ∀ i, P1hmBd (p1zfUPsi X.toP1zfPack X.toP1zfPack i)),
    P1hmZH (p1zfUPsi X.toP1zfPack X.toP1zfPack) A 6 ∧
      Nonempty (P1hmShr (p1zfUPsi X.toP1zfPack X.toP1zfPack)) := by
  obtain ⟨σ, ρ, S⟩ := p1zb_exists_sys
  obtain ⟨σ', h⟩ := p1zb_dat_of_model σ
  obtain ⟨M, hM, -, hw⟩ := p1wi_exists_model σ'
  obtain ⟨X, hX, HX, -⟩ := h M hM hw
  have k := p1hmU_witness S hX hX HX HX
  exact ⟨X, _, k, k.exists_shr⟩

end GWMemoir
