import GWMemoir.TorusThm112
import Polyfold.Chapter16.OrientationRepLocal
import Polyfold.Chapter6.OrientationBundle

/-!
# The orientation of `∂̄_{J₀}` on `Z_{0,3}(T^{2n})` as an orientation of Definition 16.6.5

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179: Theorem 1.12 (p. 9) takes an
orientation of the Cauchy–Riemann section; in the book this is 2021 Definition 16.6.5 (p. 739):
a representative `(W, F)`, a topology on `O_F` with the properties of Theorem 6.6.17 and an
orientation in the sense of Definition 12.5.4 (p. 594).  For the torus instance of
`GWMemoir.TorusThm112` (genus `0`, three marked points, class `0`, `0 < δ₀`):

* `torusModel_mor_eq_unit`: every morphism of the model ep-groupoid `X_Ψ` is a unit (the lattice
  translations are divided out in `O = E₀ / Λ'`, and `G = {1}`).
* `torus_isOrInvariant`: hence the invariance clause of Definition 12.5.4 holds for every choice
  `x ↦ o_x` (`orMor_unit`).
* `torusDbarRep_isTame`, `torusDbarRep_bump`: the object M-polyfold of the model is tame
  (`∂Z = ∅`), and has sc-smooth bump functions when `Z` has (Definition 16.1.5 (1)).
* `orientationRepOfSectionOrientation` (generic): an invariant orientation of Definition 6.6.16
  of a representative with a tame object M-polyfold, bump functions and tame germ data is an
  orientation of Definition 16.6.5, with the topology of Theorem 6.6.17.
* `torusOrientationRep`, `torusOrientationRep_a`: the orientation on the model representative
  (the hypothesis `ho` of `memoir_theorem_1_12_torus` holds by `rfl`).
* **`memoir_theorem_1_12_torus_oriented`**: Theorem 1.12 for `Z_{0,3}(T^{2n})` with this
  orientation; the inputs are the bump functions on `Z`, Gromov compactness, `m' + 1 = 2n`, an
  orientation `o` of the model functor in the sense of Definition 6.6.16, and `ev`.

## Not formalized here

An orientation of Definition 6.6.16 on the model `Σ_{pt} E₀ / Λ'` itself.  It is proved on the
local model `E₀ ◁ F` (`torus_isSectionOrientation`); its descent along `E₀ → E₀ / Λ'` needs the
local strong bundle isomorphisms over the balls on which the quotient map is injective, the
invariance of `orientθ` under the translations by `Λ'`, and the comparison of the transports
along them (`LocalIso.orxVia_comm_chart_cover`, `LocalIso.orxVia_comm_chart_bump`).
-/

set_option maxSynthPendingDepth 3

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
open GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction


/-! ### An orientation of Definition 16.6.5 from an orientation of Definition 6.6.16 -/

section Generic

universe u

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] {p : Y → Z}
  {c : StrongPolyfoldBundle p} {s : FredholmSection c}

/-- **An orientation of Definition 16.6.5 from one of Definition 6.6.16** (2021 pp. 225, 594,
739): for a representative `(W, F)` with a tame object M-polyfold admitting sc-smooth bump
functions and tame germ data of `F`, an orientation `o` of `F` in the sense of Definition 6.6.16
which is invariant under the morphisms is an orientation in the sense of Definition 12.5.4 for
the topology of Theorem 6.6.17 (`isSectionOrientation_iff_continuous`). -/
def orientationRepOfSectionOrientation (a : SectionRep c) (ha : ⟦a⟧ = s.1)
    (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hX : a.S.A.X.PObj.IsTame)
    (hbump : a.S.A.X.PObj.AdmitsBumpFunctions) (hft : a.S.A.B.IsScFredholmSectionTame a.F)
    (o : ∀ x (hs : x ∈ a.S.A.X.PObj.smoothSet), Orx a.F hft.toIsScFredholmSection x hs)
    (ho : haveI := paracompactSpace_rn_prod a.S.A.X.PObj
      haveI := paracompactSpace_rn_pullback a.S.A.B
      IsSectionOrientation a.F hft.toIsScFredholmSection o)
    (hinv : a.S.A.E.IsOrInvariant hF hbump.hasScPlusSectionsThrough o) : OrientationRep s where
  a := a
  ha := ha
  hF := hF
  hsec := hbump.hasScPlusSectionsThrough
  t := haveI := paracompactSpace_rn_prod a.S.A.X.PObj
    haveI := paracompactSpace_rn_pullback a.S.A.B
    haveI := paracompactSpace_rn_rn_prod a.S.A.X.PObj
    haveI := paracompactSpace_rn_rn_pullback a.S.A.B
    orTopology (orLocalTransport hX hbump hft hbump.hasScPlusSectionsThrough)
  isOrientationTopology := orTopology_isOrientationTopology hX hbump hft
    hbump.hasScPlusSectionsThrough
  o := o
  isOrientation := by
    have := paracompactSpace_rn_prod a.S.A.X.PObj
    have := paracompactSpace_rn_pullback a.S.A.B
    have := paracompactSpace_rn_rn_prod a.S.A.X.PObj
    have := paracompactSpace_rn_rn_pullback a.S.A.B
    exact ⟨(isSectionOrientation_iff_continuous hX hbump hft hbump.hasScPlusSectionsThrough o).1 ho,
      hinv⟩

end Generic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q : TorusQ L} (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (d : ℝ) (k' : ℕ) (δ' : ℝ)
  (hδ : 0 < δ 0)

local notation "J'" => torusJ L J₀ hsq
local notation "FbT" => torusFb L hsq hskew J' A δ h0 hmono d
local notation "h339T" => torusFb_proposition_3_39 L hsq hskew J' A δ h0 hmono d
local notation "cT" => torusCover L hsq hskew J' A δ h0 hmono d
/-- The model `W_Ψ̄ → X_Ψ` of the Gromov–Witten bundle of `T^{2n}`. -/
abbrev torusSEP := (ofProposition_3_39 (FbT) (h339T)).modelSEP (cT).Ψ

local notation "SEPT" => torusSEP L hsq hskew A δ h0 hmono d

/-- **Every morphism of the model ep-groupoid of `Z_{0,3}(T^{2n})` is a unit.** -/
theorem torusModel_mor_eq_unit (σ : (SEPT).Mor) : σ = (SEPT).X.unit ((SEPT).X.src σ) := by
  obtain ⟨⟨i, j⟩, a⟩ := σ
  cases i; cases j
  change (⟨(PUnit.unit, PUnit.unit), a⟩ : (SEPT).Mor) =
    ⟨(PUnit.unit, PUnit.unit), GroupoidStr.TransitionSet.unit a.src⟩
  congr 1
  exact torus_trans_eq_of_src rfl


section Rep

local notation "ιT" => torusFibRep L hsq hskew A δ h0 hmono d k' δ'
local notation "hdT" => torusFibRep_dbarInDom (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d) G k' δ'
local notation "hTFT" => torusU_tangentFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hLFT" => torusU_locallyFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hCR" => torus_crProps L hsq hskew A G δ h0 hmono d k' δ' hδ
local notation "FT" => dbarFunctor (FbT) (h339T) (ιT) (hdT) (cT)
local notation "hfT" => memoir_theorem_1_11_torus L hsq hskew A G δ h0 hmono d k' δ' hδ

/-- **The invariance clause of Definition 12.5.4 holds for every choice of orientations** on the
model of `Z_{0,3}(T^{2n})`: every morphism is a unit (`torusModel_mor_eq_unit`), and a unit acts
as the identity (`orMor_unit`). -/
theorem torus_isOrInvariant {f : (SEPT).Obj → (SEPT).W}
    (hF : (SEPT).E.IsScFredholmSectionFunctor f) (hsec : (SEPT).B.HasScPlusSectionsThrough)
    (o : ∀ x (hs : x ∈ (SEPT).X.PObj.smoothSet), Orx f hF.2 x hs) :
    (SEPT).E.IsOrInvariant hF hsec o := by
  intro φ x x' hx hx' hs hs'
  have hφ := torusModel_mor_eq_unit L hsq hskew A δ h0 hmono d φ
  have ht : (SEPT).X.tgt φ = (SEPT).X.src φ := by
    conv_lhs => rw [hφ]
    exact (SEPT).X.tgt_unit _
  have hxx : x = x' := hx.symm.trans (ht.symm.trans hx')
  subst hxx
  rw [(SEPT).E.orMor_unit hF hsec (hφ.trans (congrArg _ hx)) hx hx' hs]
  rfl

/-- **The model representative `(W_Ψ̄, F)` of `∂̄_J`** on `Z_{0,3}(T^{2n})`. -/
abbrev torusDbarRep : SectionRep (gwBundle (hTFT) (hLFT) (FbT) (h339T) (cT)) :=
  sectionRepOfFunctor (gwStructure (hTFT) (hLFT) (FbT) (h339T) (cT)) rfl _
    (dbarFunctor_mem_fredholm (hCR)).1

/-- The object M-polyfold of the model is tame: its degeneracy index vanishes (`∂Z = ∅`). -/
theorem torusDbarRep_isTame : (SEPT).X.PObj.IsTame :=
  (SEPT).X.isTame_of_degIndex_eq_zero
    (degIndex_eq_zero_of_boundary_eq_empty (torus_boundary L hsq hskew A δ h0 hmono d)
      (S := gwStructure (hTFT) (hLFT) (FbT) (h339T) (cT)) rfl)

/-- Sc-smooth bump functions on `Z` give sc-smooth bump functions on the object M-polyfold of the
model (2021 Definition 16.1.5 (1)). -/
theorem torusDbarRep_bump
    (hbump : (gwBundle (hTFT) (hLFT) (FbT) (h339T) (cT)).polyfold.AdmitsBumpFunctions) :
    (SEPT).X.PObj.AdmitsBumpFunctions :=
  ((gwBundle (hTFT) (hLFT) (FbT) (h339T) (cT)).polyfold.definition_16_1_5_one).1 hbump
    (gwStructure (hTFT) (hLFT) (FbT) (h339T) (cT)).toPolyfoldStructure
    (toPolyfoldStructure_mem rfl)

/-- **An orientation of `∂̄_J` on `Z_{0,3}(T^{2n})`** (2021 Definition 16.6.5, p. 739) from an
orientation `o` of the model functor in the sense of Definition 6.6.16 (2021 p. 225), for
`0 < δ₀` and `Z` with sc-smooth bump functions: the representative is the model one, the topology
of `O_F` is the one of Theorem 6.6.17, `o` is continuous for it
(`isSectionOrientation_iff_continuous`), and the invariance under the morphisms holds since every
morphism of the model is a unit (`torus_isOrInvariant`). -/
def torusOrientationRep
    (hbump : (gwBundle (hTFT) (hLFT) (FbT) (h339T) (cT)).polyfold.AdmitsBumpFunctions)
    (o : ∀ x (hs : x ∈ (SEPT).X.PObj.smoothSet), Orx (FT) (hfT).toIsScFredholmSection x hs)
    (ho : haveI := paracompactSpace_rn_prod (SEPT).X.PObj
      haveI := paracompactSpace_rn_pullback (SEPT).B
      IsSectionOrientation (FT) (hfT).toIsScFredholmSection o) :
    OrientationRep (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)) :=
  orientationRepOfSectionOrientation (torusDbarRep L hsq hskew A G δ h0 hmono d k' δ' hδ) rfl
    (dbarFunctor_mem_fredholm (hCR)) (torusDbarRep_isTame L hsq hskew A δ h0 hmono d)
    (torusDbarRep_bump L hsq hskew A δ h0 hmono d hbump) (hfT) o ho
    (torus_isOrInvariant L hsq hskew A δ h0 hmono d _ _ _)

/-- The representative of `torusOrientationRep` is the model one (the hypothesis `ho` of
`memoir_theorem_1_12_torus`). -/
theorem torusOrientationRep_a
    (hbump : (gwBundle (hTFT) (hLFT) (FbT) (h339T) (cT)).polyfold.AdmitsBumpFunctions)
    (o : ∀ x (hs : x ∈ (SEPT).X.PObj.smoothSet), Orx (FT) (hfT).toIsScFredholmSection x hs)
    (ho : haveI := paracompactSpace_rn_prod (SEPT).X.PObj
      haveI := paracompactSpace_rn_pullback (SEPT).B
      IsSectionOrientation (FT) (hfT).toIsScFredholmSection o) :
    (torusOrientationRep L hsq hskew A G δ h0 hmono d k' δ' hδ hbump o ho).a =
      sectionRepOfFunctor (gwStructure (hTFT) (hLFT) (FbT) (h339T) (cT)) rfl _
        (dbarFunctor_mem_fredholm (hCR)).1 :=
  rfl

/-- **Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})` with the orientation of Definition 16.6.5 built
here** (p. 9; 2021 Theorem 16.6.6), for `0 < δ₀` and `m' + 1 = dim E = 2n`: the representative
`(W_Ψ̄, F)`, the topology of `O_F` (Theorem 6.6.17), the continuity of `o` for it and the invariance
under the morphisms are supplied by `torusOrientationRep`; the remaining inputs are sc-smooth bump
functions on `Z`, Gromov compactness, an orientation `o` of the model functor in the sense of
Definition 6.6.16 (2021 p. 225), and the sc-smooth `ev : Z → W'`. -/
theorem memoir_theorem_1_12_torus_oriented
    (hbump : (gwBundle (hTFT) (hLFT) (FbT) (h339T) (cT)).polyfold.AdmitsBumpFunctions)
    (hcs : GromovCompactness (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR))
    {m' : ℕ} (hm : m' + 1 = Module.finrank ℝ E)
    (o : ∀ x (hs : x ∈ (SEPT).X.PObj.smoothSet), Orx (FT) (hfT).toIsScFredholmSection x hs)
    (ho : haveI := paracompactSpace_rn_prod (SEPT).X.PObj
      haveI := paracompactSpace_rn_pullback (SEPT).B
      IsSectionOrientation (FT) (hfT).toIsScFredholmSection o)
    {W' : Type 1} [TopologicalSpace W'] {dW : PolyfoldClass W'}
    (ev : ScMap (gwBundle (hTFT) (hLFT) (FbT) (h339T) (cT)).polyfold dW) :
    ∃ (n : (torusV L hsq hskew J' A δ h0 hmono d).groupoid.OrbitSpace → ℝ)
      (U' : Set (torusCat L hsq hskew A δ h0 hmono d).OrbitSpace),
      (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)).1.ControlsCompactness n U' ∧
      (∃ P : OrientedPerturbation
          (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)).1 m',
        P.IsAdmissible n U' ∧
        IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P)
          (torusOrientationRep L hsq hskew A G δ h0 hmono d k' δ' hδ hbump o ho) P) ∧
      ∀ P₀ P₁ : OrientedPerturbation
          (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)).1 m',
        P₀.IsAdmissible n U' →
        IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P)
          (torusOrientationRep L hsq hskew A G δ h0 hmono d k' δ' hδ hbump o ho) P₀ →
        P₁.IsAdmissible n U' →
        IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P)
          (torusOrientationRep L hsq hskew A G δ h0 hmono d k' δ' hδ hbump o ho) P₁ →
        ∀ τ : ScForm dW (m' + 1), ScForm.d τ = 0 → ∀ η : ScForm dW m',
          P₀.integral (ScMap.pullback ev (m' + 1) (τ + ScForm.d η)) =
            P₁.integral (ScMap.pullback ev (m' + 1) τ) :=
  memoir_theorem_1_12_torus L hsq hskew A G δ h0 hmono d k' δ' hδ hbump hcs hm
    (torusOrientationRep L hsq hskew A G δ h0 hmono d k' δ' hδ hbump o ho) rfl ev

end Rep

end GWMemoir
