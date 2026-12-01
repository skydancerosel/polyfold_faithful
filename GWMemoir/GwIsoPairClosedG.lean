import GWMemoir.GwIsoPairLCS
import GWMemoir.GwIsoRedCS

/-!
# Core-smoothness for `(Ψ, Ψ)` and `(Ψ', Ψ')` on `gwIsoPb_cat` is local constancy

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (core-smoothness,
pp. 27–28), Proposition 3.12 and Theorem 3.13 (pp. 68–70), for the family
`{Ψ = gwIsoLF_unif, Ψ' = gwIsoO_unif}` on `gwIsoPb_cat` with the core-smoothness `gwIsoPb_CS`.

* `gwIsoPc_g`: for any uniformizer, every `h ∈ M(Ψ, Ψ)` is `Ψ̂(g, s(h))` for exactly one `g`;
  multiplicative under composition, inversion and translation (`gwIsoPc_g_comp`,
  `gwIsoPc_g_inv`, `gwIsoPc_g_transl`).
* `gwIsoPc_unif_eq`: the members of `F` are `Ψ` and `Ψ'`; `gwIsoPc_CS_FF` etc.: `gwIsoPb_CS`
  for each of the four pairs.
* **`gwIsoPc_csFF_iff`**, **`gwIsoPc_csOO_iff`**: a germ in `M(Ψ, Ψ)` (on the core of `S²`) or
  in `M(Ψ', Ψ')` (on `T`) is core-smooth on `V` exactly when `V` is open and its group element
  is locally constant on `V`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The group element of a transition, for any uniformizer -/

section GenG

variable {C : GroupoidalCategory.{1}} (Ψ : C.Uniformizer)

/-- **The group element of `h ∈ M(Ψ, Ψ)`**: `h = Ψ̂(g, s(h))`. -/
def gwIsoPc_g (h : Ψ.Trans Ψ) : Ψ.G := (Ψ.hatEquiv.symm h).1

variable {Ψ}

lemma gwIsoPc_hat_g (h : Ψ.Trans Ψ) : Ψ.hat (gwIsoPc_g Ψ h, h.src) = h := by
  have e : Ψ.hat (Ψ.hatEquiv.symm h) = h := Ψ.hatEquiv.apply_symm_apply h
  have e2 : (Ψ.hatEquiv.symm h).2 = h.src := congrArg GroupoidStr.TransitionSet.src e
  calc Ψ.hat (gwIsoPc_g Ψ h, h.src) = Ψ.hat (Ψ.hatEquiv.symm h) := by rw [← e2]; rfl
    _ = h := e

lemma gwIsoPc_mor_g (h : Ψ.Trans Ψ) : Ψ.mor (gwIsoPc_g Ψ h, h.src) = h.mor :=
  congrArg GroupoidStr.TransitionSet.mor (gwIsoPc_hat_g h)

lemma gwIsoPc_tgt_g (h : Ψ.Trans Ψ) : gwIsoPc_g Ψ h • h.src = h.tgt :=
  congrArg GroupoidStr.TransitionSet.tgt (gwIsoPc_hat_g h)

lemma gwIsoPc_g_eq {h : Ψ.Trans Ψ} {g : Ψ.G} (e : Ψ.mor (g, h.src) = h.mor) :
    gwIsoPc_g Ψ h = g :=
  Ψ.mor_eq_mor_iff.1 ((gwIsoPc_mor_g h).trans e.symm)

lemma gwIsoPc_g_hat (g : Ψ.G) (x : Ψ.O) : gwIsoPc_g Ψ (Ψ.hat (g, x)) = g :=
  gwIsoPc_g_eq rfl

/-- The group element of a composite is the product. -/
lemma gwIsoPc_g_comp (a b : Ψ.Trans Ψ)
    (hc : C.toGroupoidStr.src a.mor = C.toGroupoidStr.tgt b.mor) :
    gwIsoPc_g Ψ (GroupoidStr.TransitionSet.comp a b hc) = gwIsoPc_g Ψ a * gwIsoPc_g Ψ b := by
  have hab : a.src = gwIsoPc_g Ψ b • b.src := by
    rw [gwIsoPc_tgt_g]
    exact Ψ.injective_obj (a.src_mor.symm.trans (hc.trans b.tgt_mor))
  apply gwIsoPc_g_eq
  change Ψ.mor (gwIsoPc_g Ψ a * gwIsoPc_g Ψ b, b.src) = C.toGroupoidStr.comp a.mor b.mor
  rw [← gwIsoPc_mor_g a, ← gwIsoPc_mor_g b]
  exact Ψ.functor.mor_comp (gwIsoPc_g Ψ a, a.src) (gwIsoPc_g Ψ b, b.src) hab

/-- The group element of an inverse is the inverse. -/
lemma gwIsoPc_g_inv (h : Ψ.Trans Ψ) : gwIsoPc_g Ψ h.inv = (gwIsoPc_g Ψ h)⁻¹ := by
  apply gwIsoPc_g_eq
  change Ψ.mor ((gwIsoPc_g Ψ h)⁻¹, h.tgt) = C.toGroupoidStr.inv h.mor
  rw [← gwIsoPc_tgt_g h, ← gwIsoPc_mor_g h]
  exact Ψ.functor.mor_inv (gwIsoPc_g Ψ h, h.src)

/-- Translation by `g` multiplies the group element by `g`. -/
lemma gwIsoPc_g_transl (g : Ψ.G) (a : Ψ.Trans Ψ) :
    gwIsoPc_g Ψ (transl g a) = g * gwIsoPc_g Ψ a := by
  change gwIsoPc_g Ψ (GroupoidStr.TransitionSet.comp (Ψ.hat (g, a.tgt)) a
    (GroupoidStr.TransitionSet.mor_composable_of_src_eq_tgt rfl)) = _
  rw [gwIsoPc_g_comp, gwIsoPc_g_hat]

/-- A transition with group element `1` is the unit. -/
lemma gwIsoPc_eq_unit_of_g {h : Ψ.Trans Ψ} (e : gwIsoPc_g Ψ h = 1) :
    h = GroupoidStr.TransitionSet.unit h.src := by
  calc h = Ψ.hat (gwIsoPc_g Ψ h, h.src) := (gwIsoPc_hat_g h).symm
    _ = _ := by rw [e, Ψ.hat_one]

end GenG

/-! ## 2. Local constancy of the group element under the operations on germs -/

section GenLC

variable {C : GroupoidalCategory.{1}} {U : C.UniformizerConstruction}

/-- Translation keeps the local constancy of the group element. -/
lemma gwIsoPc_LC_transl {Ψ : C.Uniformizer} {Φ : Ψ.O → Ψ.Trans Ψ} {V : Set Ψ.O} (g : Ψ.G)
    (h : gwIsoRed_LC (fun q => gwIsoPc_g Ψ (Φ q)) V) :
    gwIsoRed_LC (fun q => gwIsoPc_g Ψ (transl g (Φ q))) V := fun q hq => by
  filter_upwards [h q hq] with q' e
  rw [gwIsoPc_g_transl, gwIsoPc_g_transl]
  exact congrArg (g * ·) e

/-- Inversion keeps the local constancy of the group element. -/
lemma gwIsoPc_LC_inv {Ψ : C.Uniformizer} {Φ : Ψ.O → Ψ.Trans Ψ} {V : Set Ψ.O} {ginv : Ψ.O → Ψ.O}
    {W : Set Ψ.O} (h : gwIsoRed_LC (fun q => gwIsoPc_g Ψ (Φ q)) V) (hW : IsOpen W)
    (hc : ContinuousOn ginv W) (hm : MapsTo ginv W V) :
    gwIsoRed_LC (fun p => gwIsoPc_g Ψ (Φ (ginv p)).inv) W := fun p hp => by
  have hca : ContinuousAt ginv p := hc.continuousAt (hW.mem_nhds hp)
  filter_upwards [hca.preimage_mem_nhds (h _ (hm hp))] with p' e
  have e' : gwIsoPc_g Ψ (Φ (ginv p')) = gwIsoPc_g Ψ (Φ (ginv p)) := e
  change gwIsoPc_g Ψ (Φ (ginv p')).inv = gwIsoPc_g Ψ (Φ (ginv p)).inv
  rw [gwIsoPc_g_inv, gwIsoPc_g_inv, e']

/-- Composition keeps the local constancy of the group element. -/
lemma gwIsoPc_LC_comp {Ψ : U.Unif} {Φ Φ' : Ψ.1.O → Ψ.1.Trans Ψ.1} {V V' : Set Ψ.1.O}
    (d : Ψ.1.Trans Ψ.1) (h : gwIsoRed_LC (fun q => gwIsoPc_g Ψ.1 (Φ q)) V)
    (h' : gwIsoRed_LC (fun q => gwIsoPc_g Ψ.1 (Φ' q)) V') (hV : IsOpen V) (hV' : IsOpen V')
    (hs' : ∀ q ∈ V', (Φ' q).src = q) (hc : ContinuousOn (fun q => (Φ q).tgt) V) :
    gwIsoRed_LC (fun q => gwIsoPc_g Ψ.1 (compGerm U Φ' Φ d q))
      (V ∩ (fun q => (Φ q).tgt) ⁻¹' V') := by
  have hW : IsOpen (V ∩ (fun q => (Φ q).tgt) ⁻¹' V') := hc.isOpen_inter_preimage hV hV'
  have hcomp : ∀ q ∈ V ∩ (fun q => (Φ q).tgt) ⁻¹' V', gwIsoPc_g Ψ.1 (compGerm U Φ' Φ d q) =
      gwIsoPc_g Ψ.1 (Φ' (Φ q).tgt) * gwIsoPc_g Ψ.1 (Φ q) := fun q hq => by
    rw [compGerm_eq U Φ' Φ d q
      (GroupoidStr.TransitionSet.mor_composable_of_src_eq_tgt (hs' _ hq.2)), gwIsoPc_g_comp]
  intro q hq
  have hct : ContinuousAt (fun q => (Φ q).tgt) q := hc.continuousAt (hV.mem_nhds hq.1)
  filter_upwards [hW.mem_nhds hq, h q hq.1, hct.preimage_mem_nhds (h' _ hq.2)]
    with q' hq' e e'
  have e1 : gwIsoPc_g Ψ.1 (Φ q') = gwIsoPc_g Ψ.1 (Φ q) := e
  have e2 : gwIsoPc_g Ψ.1 (Φ' (Φ q').tgt) = gwIsoPc_g Ψ.1 (Φ' (Φ q).tgt) := e'
  change gwIsoPc_g Ψ.1 (compGerm U Φ' Φ d q') = gwIsoPc_g Ψ.1 (compGerm U Φ' Φ d q)
  rw [hcomp q' hq', hcomp q hq, e1, e2]

end GenLC

/-! ## 3. The four pairs -/

section Pair

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "ha" => gwIsoKP_a1_half hF ha1
local notation "ΨF" => gwIsoPb_PsiF om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "ΨO" => gwIsoPb_PsiO om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "UP" => gwIsoPb_UC om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "UF" => gwIsoPb_unifF om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "UO" => gwIsoPb_unifO om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "RT" => gwIsoPa_IsTorPt ha0 (ha)
local notation "CSP" => gwIsoPb_CS om S j hD hS hF hδ0 hδ hβ ha0 ha1

/-- The members of `F` are `Ψ` and `Ψ'`. -/
lemma gwIsoPc_unif_eq (Ψ : (UP).Unif) : Ψ = UF ∨ Ψ = UO := by
  rcases gwIsoPb_unif_cases om S j hD hS hF hδ0 hδ hβ ha0 ha1 Ψ with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

/-- Core-smoothness of a germ in `M(Ψ, Ψ)`: read on the core of `S²`. -/
def gwIsoPc_csFF (Φ : (ΨF).O → (ΨF).Trans (ΨF)) (V : Set (ΨF).O) : Prop :=
  letI := MPolyfold.paracompactSpace_prod (ΨF).P gwIsoTC_S2Poly
  ((ΨF).P.prod gwIsoTC_S2Poly).IsScSmoothOn gwIsoTC_S2Poly
    (fun x => gwIsoTC_coreMap (Φ x.1).mor.1 x.2) (V ×ˢ gwIsoTC_core)

/-- Core-smoothness of a germ in `M(Ψ, Ψ')`: from the core of `S²` to `T`. -/
def gwIsoPc_csFO (Φ : (ΨF).O → (ΨF).Trans (ΨO)) (V : Set (ΨF).O) : Prop :=
  letI := MPolyfold.paracompactSpace_prod (ΨF).P gwIsoTC_S2Poly
  ((ΨF).P.prod gwIsoTC_S2Poly).IsScSmoothOn gwIsoPa_TPoly
    (fun x => gwIsoPa_read gwIsoTC_IsCorePt RT (Φ x.1).mor.1 x.2) (V ×ˢ gwIsoTC_core)

/-- Core-smoothness of a germ in `M(Ψ', Ψ')`: on `T`. -/
def gwIsoPc_csOO (Φ : (ΨO).O → (ΨO).Trans (ΨO)) (V : Set (ΨO).O) : Prop :=
  letI := MPolyfold.paracompactSpace_prod (ΨO).P gwIsoPa_TPoly
  ((ΨO).P.prod gwIsoPa_TPoly).IsScSmoothOn gwIsoPa_TPoly
    (fun x => gwIsoPa_read RT RT (Φ x.1).mor.1 x.2) (V ×ˢ univ)

/-- Core-smoothness of a germ in `M(Ψ', Ψ)`: on `T`, the targets read through
`sh_{m(a)} ∘ Φ_a` (`gwIsoPb_IsTorPtB`). -/
def gwIsoPc_csOF (Φ : (ΨO).O → (ΨO).Trans (ΨF)) (V : Set (ΨO).O) : Prop :=
  letI := MPolyfold.paracompactSpace_prod (ΨO).P gwIsoPa_TPoly
  ((ΨO).P.prod gwIsoPa_TPoly).IsScSmoothOn gwIsoPa_TPoly
    (fun x => gwIsoPa_read RT (gwIsoPb_IsTorPtB a₀) (Φ x.1).mor.1 x.2) (V ×ˢ univ)

lemma gwIsoPc_CS_FF (Φ : (ΨF).O → (ΨF).Trans (ΨF)) (V : Set (ΨF).O) :
    CSP UF UF Φ V ↔ gwIsoPc_csFF om S j hD hS hF hδ0 hδ hβ ha0 ha1 Φ V := by
  have hne := gwIsoPb_PsiF_ne_PsiO om S j hD hS hF hδ0 hδ hβ ha0 ha1
  exact ⟨fun h => h.1 rfl rfl, fun h => ⟨fun _ _ => h, fun _ e => (hne e).elim,
    fun e _ => (hne e).elim, fun e _ => (hne e).elim⟩⟩

lemma gwIsoPc_CS_FO (Φ : (ΨF).O → (ΨF).Trans (ΨO)) (V : Set (ΨF).O) :
    CSP UF UO Φ V ↔ gwIsoPc_csFO om S j hD hS hF hδ0 hδ hβ ha0 ha1 Φ V := by
  have hne := gwIsoPb_PsiF_ne_PsiO om S j hD hS hF hδ0 hδ hβ ha0 ha1
  exact ⟨fun h => h.2.1 rfl rfl, fun h => ⟨fun _ e => (hne e.symm).elim, fun _ _ => h,
    fun e _ => (hne e).elim, fun e _ => (hne e).elim⟩⟩

lemma gwIsoPc_CS_OO (Φ : (ΨO).O → (ΨO).Trans (ΨO)) (V : Set (ΨO).O) :
    CSP UO UO Φ V ↔ gwIsoPc_csOO om S j hD hS hF hδ0 hδ hβ ha0 ha1 Φ V := by
  have hne := gwIsoPb_PsiF_ne_PsiO om S j hD hS hF hδ0 hδ hβ ha0 ha1
  exact ⟨fun h => h.2.2.1 rfl rfl, fun h => ⟨fun e _ => (hne e.symm).elim,
    fun e _ => (hne e.symm).elim, fun _ _ => h, fun _ e => (hne e.symm).elim⟩⟩

lemma gwIsoPc_CS_OF (Φ : (ΨO).O → (ΨO).Trans (ΨF)) (V : Set (ΨO).O) :
    CSP UO UF Φ V ↔ gwIsoPc_csOF om S j hD hS hF hδ0 hδ hβ ha0 ha1 Φ V := by
  have hne := gwIsoPb_PsiF_ne_PsiO om S j hD hS hF hδ0 hδ hβ ha0 ha1
  exact ⟨fun h => h.2.2.2 rfl rfl, fun h => ⟨fun e _ => (hne e.symm).elim,
    fun e _ => (hne e.symm).elim, fun _ e => (hne e).elim, fun _ _ => h⟩⟩

/-- **An element of `M(Ψ, Ψ)` reads on the core as its group element acting on `S²`.** -/
lemma gwIsoPc_readFF (k : (ΨF).Trans (ΨF)) {z : S2} (hz : z ∈ gwIsoTC_core) :
    gwIsoTC_coreMap k.mor.1 z = gwIso_dom (gwIsoPc_g (ΨF) k).down z := by
  have e := gwIsoLTC_coreMap_morG om S j hD hS hF hδ0 hδ hβ (gwIsoPc_g (ΨF) k).down k.src.down hz
  change gwIsoTC_coreMap ((ΨF).hat (gwIsoPc_g (ΨF) k, k.src)).mor.1 z = _ at e
  rwa [gwIsoPc_hat_g] at e

/-- **An element of `M(Ψ', Ψ')` reads on `T` as `t ↦ ±t`.** -/
lemma gwIsoPc_readOO (k : (ΨO).Trans (ΨO)) (t : GwIsoPaT) :
    gwIsoPa_read RT RT k.mor.1 t = gwIsoPa_sgn (gwIsoPc_g (ΨO) k).down t := by
  have e := gwIsoPb_read_morO om S j hD hS hF hδ0 hβ ha0 ha1 (gwIsoPc_g (ΨO) k).down
    k.src.down t
  change gwIsoPa_read RT RT ((ΨO).hat (gwIsoPc_g (ΨO) k, k.src)).mor.1 t = _ at e
  rwa [gwIsoPc_hat_g] at e

/-- **Core-smoothness in `M(Ψ, Ψ)` is local constancy of the group element.** -/
theorem gwIsoPc_csFF_iff {Φ : (ΨF).O → (ΨF).Trans (ΨF)} {V : Set (ΨF).O} :
    gwIsoPc_csFF om S j hD hS hF hδ0 hδ hβ ha0 ha1 Φ V ↔
      IsOpen V ∧ gwIsoRed_LC (fun q => gwIsoPc_g (ΨF) (Φ q)) V := by
  let _ := MPolyfold.paracompactSpace_prod (ΨF).P gwIsoTC_S2Poly
  constructor
  · intro hCS
    have hc1 : Continuous fun q : (ΨF).O => (q, (pt 1 : S2)) :=
      continuous_id.prodMk continuous_const
    have hV : IsOpen V := by
      have ho : IsOpen (V ×ˢ gwIsoTC_core) := hCS.isOpen
      have := ho.preimage hc1
      rwa [show (fun q : (ΨF).O => (q, (pt 1 : S2))) ⁻¹' (V ×ˢ gwIsoTC_core) = V by
        ext q; simp [gwIsoTC_pt1_core]] at this
    refine ⟨hV, fun q₀ hq₀ => ?_⟩
    set f : (ΨF).O → S2 := fun q => gwIsoTC_coreMap (Φ q).mor.1 (pt 1) with hf_def
    have hf : ContinuousOn f V :=
      hCS.continuousOn.comp hc1.continuousOn fun q hq => ⟨hq, gwIsoTC_pt1_core⟩
    have hval : ∀ q, f q = gwIso_dom (gwIsoPc_g (ΨF) (Φ q)).down (pt 1) := fun q =>
      gwIsoPc_readFF om S j hD hS hF hδ0 hδ hβ ha0 ha1 (Φ q) gwIsoTC_pt1_core
    have hfc : ContinuousAt f q₀ := hf.continuousAt (hV.mem_nhds hq₀)
    have hne : f q₀ ≠ gwIso_R (gwIso_dom (gwIsoPc_g (ΨF) (Φ q₀)).down (pt 1)) := by
      rw [hval]
      exact (gwIsoTC_R_dom_ne _).symm
    filter_upwards [hfc.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hne)] with q hq
    rcases gwIsoTC_dom_eq_or (gwIsoPc_g (ΨF) (Φ q)) (gwIsoPc_g (ΨF) (Φ q₀)) with e | e
    · exact e
    · exact absurd ((hval q).trans e) hq
  · rintro ⟨hV, hLC⟩
    refine gwIsoRed_isScSmoothOn_of_local (hV.prod gwIsoTC_isOpen_core) fun x hx => ?_
    obtain ⟨N, hNsub, hNo, hxN⟩ := mem_nhds_iff.1 (hLC x.1 hx.1)
    refine ⟨(N ∩ V) ×ˢ gwIsoTC_core, ⟨⟨hxN, hx.1⟩, hx.2⟩, ?_⟩
    have hsm : ((ΨF).P.prod gwIsoTC_S2Poly).IsScSmoothOn gwIsoTC_S2Poly
        (gwIso_dom (gwIsoPc_g (ΨF) (Φ x.1)).down ∘ Prod.snd) ((N ∩ V) ×ˢ gwIsoTC_core) :=
      (MPolyfold.IsScSmoothMap.comp (gwIsoTC_dom_isScSmooth _)
        (MPolyfold.isScSmoothMap_snd (ΨF).P gwIsoTC_S2Poly)).mono
        ((hNo.inter hV).prod gwIsoTC_isOpen_core) (subset_univ _)
    refine hsm.congr fun y hy => ?_
    have e : gwIsoPc_g (ΨF) (Φ y.1) = gwIsoPc_g (ΨF) (Φ x.1) := hNsub hy.1.1
    change gwIso_dom _ y.2 = gwIsoTC_coreMap (Φ y.1).mor.1 y.2
    rw [gwIsoPc_readFF om S j hD hS hF hδ0 hδ hβ ha0 ha1 (Φ y.1) hy.2, e]

/-- **Core-smoothness in `M(Ψ', Ψ')` is local constancy of the group element.** -/
theorem gwIsoPc_csOO_iff {Φ : (ΨO).O → (ΨO).Trans (ΨO)} {V : Set (ΨO).O} :
    gwIsoPc_csOO om S j hD hS hF hδ0 hδ hβ ha0 ha1 Φ V ↔
      IsOpen V ∧ gwIsoRed_LC (fun q => gwIsoPc_g (ΨO) (Φ q)) V := by
  let _ := MPolyfold.paracompactSpace_prod (ΨO).P gwIsoPa_TPoly
  constructor
  · intro hCS
    have hc1 : Continuous fun q : (ΨO).O => (q, gwIsoPa_t0 a₀) :=
      continuous_id.prodMk continuous_const
    have hV : IsOpen V := by
      have ho : IsOpen (V ×ˢ (univ : Set GwIsoPaT)) := hCS.isOpen
      have := ho.preimage hc1
      rwa [show (fun q : (ΨO).O => (q, gwIsoPa_t0 a₀)) ⁻¹' (V ×ˢ univ) = V by
        ext q; simp] at this
    refine ⟨hV, fun q₀ hq₀ => ?_⟩
    set f : (ΨO).O → GwIsoPaT := fun q => gwIsoPa_read RT RT (Φ q).mor.1 (gwIsoPa_t0 a₀)
      with hf_def
    have hf : ContinuousOn f V :=
      hCS.continuousOn.comp hc1.continuousOn fun q hq => ⟨hq, mem_univ _⟩
    have hval : ∀ q, f q = gwIsoPa_sgn (gwIsoPc_g (ΨO) (Φ q)).down (gwIsoPa_t0 a₀) := fun q =>
      gwIsoPc_readOO om S j hD hS hF hδ0 hδ hβ ha0 ha1 (Φ q) _
    have hfc : ContinuousAt f q₀ := hf.continuousAt (hV.mem_nhds hq₀)
    have hne : f q₀ ≠ -gwIsoPa_sgn (gwIsoPc_g (ΨO) (Φ q₀)).down (gwIsoPa_t0 a₀) := by
      rw [hval]
      exact (gwIsoPa_sgn_ne (gwIsoPa_t0_ne ha0 (ha)) _).symm
    filter_upwards [hfc.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hne)] with q hq
    rcases gwIsoPa_sgn_two (gwIsoPc_g (ΨO) (Φ q₀)) (gwIsoPc_g (ΨO) (Φ q)) (gwIsoPa_t0 a₀)
      with e | e
    · exact e
    · exact absurd ((hval q).trans e) hq
  · rintro ⟨hV, hLC⟩
    refine gwIsoRed_isScSmoothOn_of_local (hV.prod isOpen_univ) fun x hx => ?_
    obtain ⟨N, hNsub, hNo, hxN⟩ := mem_nhds_iff.1 (hLC x.1 hx.1)
    refine ⟨(N ∩ V) ×ˢ univ, ⟨⟨hxN, hx.1⟩, mem_univ _⟩, ?_⟩
    have hsm : ((ΨO).P.prod gwIsoPa_TPoly).IsScSmoothOn gwIsoPa_TPoly
        (gwIsoPa_sgn (gwIsoPc_g (ΨO) (Φ x.1)).down ∘ Prod.snd) ((N ∩ V) ×ˢ univ) :=
      (MPolyfold.IsScSmoothMap.comp (gwIsoPa_sgn_isScSmooth _)
        (MPolyfold.isScSmoothMap_snd (ΨO).P gwIsoPa_TPoly)).mono
        ((hNo.inter hV).prod isOpen_univ) (subset_univ _)
    refine hsm.congr fun y hy => ?_
    have e : gwIsoPc_g (ΨO) (Φ y.1) = gwIsoPc_g (ΨO) (Φ x.1) := hNsub hy.1.1
    change gwIsoPa_sgn _ y.2 = gwIsoPa_read RT RT (Φ y.1).mor.1 y.2
    rw [gwIsoPc_readOO om S j hD hS hF hδ0 hδ hβ ha0 ha1 (Φ y.1), e]

end Pair

end GWMemoir
