import GWMemoir.General.RenumberingDomains
import GWMemoir.General.RenumberingEstimates
import GWMemoir.General.FredholmCRSection

/-!
# The numbering of the marked points: the forms and the filled section

H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 and §4.2–4.4.

## Main definitions and results

* `isForm_renumbered`, `formSpace_renumbered`, `forms_renumbered`: the forms and their sc-Banach spaces;
* `formsRenumbering`: the identity between them; **`form_formsRenumbering`**: it does not change the forms;
* `projForm_renumbered`, `filledCR_renumbered`: the projections `ρ_a` and the filled section;
* `permutedForms`: the identity `F → F^σ` for good data `D` and `D^σ`, `permutedForms_mem_hatFibre`: the fibres of `K̂`;
* **`fill_permuted`**: the filled section of `D^σ` is that of `D`;
* **`liftForm_permuted`**: `Ξ^σ(q, ξ) = Ξ(q, ξ)`; **`fibreMap_permuted`**: the transitions on the fibres are the same.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ}

section Forms

variable {X : NodalSurface m} {u : X.S → Q} {A : HolAtlas (E := E) X u} (e : Fin m ↪ X.S) (h : range e = range X.marked)
  (JJ : ComplexAlong (E := E) u)

/-- The complex structure along `u`. -/
def renumberedComplex : ComplexAlong (E := E) (X := renumberedSurface X e h) u := ⟨JJ.J, JJ.sq, JJ.smooth⟩

variable {JJ}

theorem formCont_renumbered {ξ : Form E X} {y : X.S} :
    FormCont (E := E) (X := renumberedSurface X e h) u ξ y ↔ FormCont (X := X) u ξ y := by
  constructor
  · rintro ⟨κ, hκ, H⟩; exact ⟨κ, (holChart_renumbered h).1 hκ, H⟩
  · rintro ⟨κ, hκ, H⟩; exact ⟨κ, (holChart_renumbered h).2 hκ, H⟩

/-- **The `(0,1)`-forms.** -/
theorem isForm_renumbered {ξ : Form E X} :
    IsForm (X := renumberedSurface X e h) (renumberedComplex e h JJ) ξ ↔ IsForm JJ ξ :=
  ⟨fun H => ⟨H.anti, fun y hy => (formCont_renumbered e h).1 (H.cont y hy), H.node⟩,
    fun H => ⟨H.anti, fun y hy => (formCont_renumbered e h).2 (H.cont y hy), H.node⟩⟩

variable (JJ) in
/-- The space of the representatives. -/
theorem formSpace_renumbered (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) :
    (renumberedAtlas A e h).formSpace (renumberedComplex e h JJ) δ h0 hmono hu = A.formSpace JJ δ h0 hmono hu := by
  refine SetLike.ext fun v => ?_
  constructor
  · rintro ⟨ξ, h1, h2⟩; exact ⟨ξ, (isForm_renumbered e h).1 h1, h2⟩
  · rintro ⟨ξ, h1, h2⟩; exact ⟨ξ, (isForm_renumbered e h).2 h1, h2⟩

variable (JJ) in
/-- **The sc-Banach space of the forms does not depend on the numbering.** -/
theorem forms_renumbered (hc : IsCentre A δ) :
    hc.forms JJ = (isCentre_renumbered e h hc).forms (renumberedComplex e h JJ) :=
  ofSubspace_eq (S := A.formBlocks δ hc.pos.le hc.mono) (HolAtlas.formsDense hc.smooth hc.sep JJ)
    (HolAtlas.formsDense (A := renumberedAtlas A e h) hc.smooth hc.sep (renumberedComplex e h JJ)) (formSpace_renumbered e h JJ hc.pos.le hc.mono hc.smooth).symm

variable (JJ) in
/-- The identity `F → F^σ`. -/
def formsRenumbering (hc : IsCentre A δ) :
    ScOperator (hc.forms JJ) ((isCentre_renumbered e h hc).forms (renumberedComplex e h JJ)) :=
  subspaceOperator (S := A.formBlocks δ hc.pos.le hc.mono) (HolAtlas.formsDense hc.smooth hc.sep JJ)
    (HolAtlas.formsDense (A := renumberedAtlas A e h) hc.smooth hc.sep (renumberedComplex e h JJ)) (formSpace_renumbered e h JJ hc.pos.le hc.mono hc.smooth).symm

theorem formsRenumbering_val (hc : IsCentre A δ) (w : hc.forms JJ 0) : (formsRenumbering e h JJ hc 0 w).1 = w.1 :=
  subspaceOperator_val (S := A.formBlocks δ hc.pos.le hc.mono) (HolAtlas.formsDense hc.smooth hc.sep JJ)
    (HolAtlas.formsDense (A := renumberedAtlas A e h) hc.smooth hc.sep (renumberedComplex e h JJ))
    (formSpace_renumbered e h JJ hc.pos.le hc.mono hc.smooth).symm w

/-- **The forms are the same.** -/
theorem form_formsRenumbering (hc : IsCentre A δ) (w : hc.forms JJ 0) :
    (isCentre_renumbered e h hc).form (renumberedComplex e h JJ) (formsRenumbering e h JJ hc 0 w) = hc.form JJ w := by
  have h1 := (isCentre_renumbered e h hc).isFormRep_form (formsRenumbering e h JJ hc 0 w)
  rw [formsRenumbering_val] at h1
  exact HolAtlas.IsFormRep.form_unique (A := A) (δ := δ) (h0 := hc.pos.le) (hmono := hc.mono) hc.smooth hc.sep
    ((isForm_renumbered e h).1 ((isCentre_renumbered e h hc).isForm_form _)) (hc.isForm_form w) h1 (hc.isFormRep_form w)

/-- The projection `ρ_a`. -/
theorem projForm_renumbered (β : ℝ → ℝ) (a : X.nodes → ℂ) (ξ : Form E X) :
    (renumberedAtlas A e h).projForm (renumberedComplex e h JJ) β a ξ = A.projForm JJ β a ξ := rfl

/-- **The principal part of the filled section.** -/
theorem filledCR_renumbered (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) (β : ℝ → ℝ) (a : X.nodes → ℂ)
    (j' : AlmostComplexStructure E2 X.S) (η : Section E X) :
    (renumberedAtlas A e h).filledCR J L β a (renumberedComplex e h JJ) j' η = A.filledCR J L β a JJ j' η := rfl

end Forms

section FormClasses

variable {X : NodalSurface m} {e : Fin m ↪ X.S} (h : range e = range X.marked) {u : X.S → Q}

theorem formReg_renumbered {k : ℕ} {ξ : Form E X} {y : X.S} :
    FormReg (X := renumberedSurface X e h) u k ξ y ↔ FormReg (X := X) u k ξ y := by
  constructor
  · rintro ⟨κ, hκ, H⟩; exact ⟨κ, (holChart_renumbered h).1 hκ, H⟩
  · rintro ⟨κ, hκ, H⟩; exact ⟨κ, (holChart_renumbered h).2 hκ, H⟩

theorem formEnd_renumbered {k : ℕ} {ε : ℝ} {ξ : Form E X} {y : X.S} :
    FormEnd (X := renumberedSurface X e h) u k ε ξ y ↔ FormEnd (X := X) u k ε ξ y := by
  constructor
  · rintro ⟨κ, hκ, H⟩; exact ⟨κ, (holChart_renumbered h).1 hκ, H⟩
  · rintro ⟨κ, hκ, H⟩; exact ⟨κ, (holChart_renumbered h).2 hκ, H⟩

theorem formClass_renumbered {k : ℕ} {ε : ℝ} {ξ : Form E X} :
    FormClass (X := renumberedSurface X e h) u k ε ξ ↔ FormClass (X := X) u k ε ξ :=
  and_congr (forall_congr' fun _ => imp_congr Iff.rfl (formReg_renumbered h))
    (forall_congr' fun _ => imp_congr Iff.rfl (formEnd_renumbered h))

end FormClasses

/-! ## 2. The good data -/

section Data

open GoodData

variable (σ : Equiv.Perm (Fin m)) {α α' : StableMap om m 3 (δ 0)} (D : GoodData α) (J : AlmostComplexStructure E Q)

theorem isShort_permuted (h : D.IsShort J) : (permutedData σ D).IsShort J := h

theorem isWithinExpRadius_permuted (h : D.IsWithinExpRadius) : (permutedData σ D).IsWithinExpRadius := h

/-- **The identity `F → F^σ`** between the spaces of the forms along `u`. -/
def permutedForms : ScOperator (D.Fu J) ((permutedData σ D).Fu J) :=
  formsRenumbering (permutedMarked σ α.dom) (range_permutedMarked σ α.dom) (D.JJ J) D.centre

/-- Its inverse. -/
def unpermutedForms : ScOperator ((permutedData σ D).Fu J) (D.Fu J) :=
  subspaceOperator (S := D.A.formBlocks δ D.centre.pos.le D.centre.mono)
    (HolAtlas.formsDense (A := (permutedData σ D).A) D.centre.smooth D.centre.sep ((permutedData σ D).JJ J))
    (HolAtlas.formsDense D.centre.smooth D.centre.sep (D.JJ J))
    (formSpace_renumbered (permutedMarked σ α.dom) (range_permutedMarked σ α.dom) (D.JJ J) D.centre.pos.le D.centre.mono
      D.centre.smooth)

variable {J} in
/-- **The forms are the same.** -/
theorem formOf_permutedForms (w : D.Fu J 0) : (permutedData σ D).formOf J (permutedForms σ D J 0 w) = D.formOf J w :=
  form_formsRenumbering (permutedMarked σ α.dom) (range_permutedMarked σ α.dom) D.centre w

variable {J} in
theorem unpermutedForms_permutedForms (w : D.Fu J 0) : unpermutedForms σ D J 0 (permutedForms σ D J 0 w) = w :=
  subspaceOperator_symm_apply (S := D.A.formBlocks δ D.centre.pos.le D.centre.mono)
    (HolAtlas.formsDense D.centre.smooth D.centre.sep (D.JJ J))
    (HolAtlas.formsDense (A := (permutedData σ D).A) D.centre.smooth D.centre.sep ((permutedData σ D).JJ J))
    (formSpace_renumbered (permutedMarked σ α.dom) (range_permutedMarked σ α.dom) (D.JJ J) D.centre.pos.le D.centre.mono
      D.centre.smooth).symm w

variable {J} in
theorem permutedForms_unpermutedForms (w : (permutedData σ D).Fu J 0) :
    permutedForms σ D J 0 (unpermutedForms σ D J 0 w) = w :=
  subspaceOperator_symm_apply (S := D.A.formBlocks δ D.centre.pos.le D.centre.mono)
    (HolAtlas.formsDense (A := (permutedData σ D).A) D.centre.smooth D.centre.sep ((permutedData σ D).JJ J))
    (HolAtlas.formsDense D.centre.smooth D.centre.sep (D.JJ J)) _ w

/-! ## 3. The fibres, the lifted forms and the transitions -/

variable {D J} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}

/-- **The fibres of `K̂`.** -/
theorem permutedForms_mem_hatFibre {q : D.params o hβ} {i : ℕ} {w : D.Fu J 0} :
    permutedForms σ D J 0 w ∈ hatFibre J (permutedPar σ q) i ↔ w ∈ hatFibre J q i := by
  rw [mem_hatFibre, mem_hatFibre, formOf_permutedForms]
  exact and_congr Iff.rfl (formClass_renumbered (range_permutedMarked σ α.dom))

theorem mem_fillDom_permuted {p : D.ParSp 0} : p ∈ (permutedData σ D).fillDom ↔ p ∈ D.fillDom := Iff.rfl

/-- **The filled section**: `f̂^σ = f̂` on the domain. -/
theorem fill_permuted (hU : D.IsShort J) {p : D.ParSp 0} (hp : p ∈ D.fillDom) :
    fill (D := permutedData σ D) hβ (isShort_permuted σ D J hU) p = permutedForms σ D J 0 (fill hβ hU p) := by
  refine (permutedData σ D).centre.form_injective ?_
  refine (formOf_fill (D := permutedData σ D) hβ (isShort_permuted σ D J hU) hp).trans ?_
  refine Eq.trans ?_ (formOf_permutedForms σ D (fill hβ hU p)).symm
  exact Eq.trans rfl (formOf_fill hβ hU hp).symm

end Data

/-! ## 4. The lifted forms and the transitions -/

variable (σ : Equiv.Perm (Fin m))

section LiftedForm

variable {X : NodalSurface m} {u : X.S → Q} {e : Fin m ↪ X.S} (h : range e = range X.marked) {𝒟 : SmallDiskStructure X}
  {A : HolAtlas (E := E) X u} {β : ℝ → ℝ} {a : GluingPar X} {κ : AlmostComplexStructure E2 X.S} {J : AlmostComplexStructure E Q}
  {L : LocalAddition E Q} {η : Section E X} {ξ : Form E X}

/-- **The form `Ξ(a, v, η, ξ)` does not depend on the numbering.** -/
theorem liftedForm_renumbered {𝒟σ : SmallDiskStructure (renumberedSurface X e h)} {Aσ : HolAtlas (E := E) (renumberedSurface X e h) u}
    {aσ : GluingPar X} {κσ : AlmostComplexStructure E2 X.S} {Lσ : LocalAddition E Q} {ησ ξσ}
    (e1 : 𝒟σ = renumberedDisks e h 𝒟) (e2 : Aσ = renumberedAtlas A e h) (e3 : aσ = a) (e4 : κσ = κ) (e5 : Lσ = L) (e6 : ησ = η)
    (e7 : ξσ = ξ) (H : 𝒟.IsGluingData A) (Hσ : 𝒟σ.IsGluingData Aσ) (hβ : IsCutoff β) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    (hκ : 𝒟.AgreesOn κ) (hκσ : 𝒟σ.AgreesOn κσ) (p : X.S) :
    SmallDiskStructure.liftedForm (X := renumberedSurface X e h) (a := aσ) J Lσ Hσ hβ hu hκσ ησ ξσ (𝒟σ.proj aσ.toPlumbing p) =
      SmallDiskStructure.liftedForm (a := a) J L H hβ hu hκ η ξ (𝒟.proj a.toPlumbing p) := by
  subst e1 e2 e3 e4 e5 e6 e7
  rfl

end LiftedForm

section Glue

variable {δ₀ : ℝ} {α α' : StableMap om m 3 δ₀} {𝒟 : SmallDiskStructure α.dom} {𝒟' : SmallDiskStructure α'.dom}
  {L L' : LocalAddition E Q} {ψ : nodalPts α.dom → OpenPartialHomeomorph Q E}
  {ψ' : nodalPts α'.dom → OpenPartialHomeomorph Q E} {β β' : ℝ → ℝ} {c : PlumbingPar α.dom} {c' : PlumbingPar α'.dom}
  {k : AlmostComplexStructure E2 α.dom.S} {k' : AlmostComplexStructure E2 α'.dom.S}
  {η : Section E α.dom} {η' : Section E α'.dom} (h0 : 0 < δ₀) (h1 : δ₀ < 2 * Real.pi) (hβ : IsCutoff β) (hβ' : IsCutoff β')
  (hT : SmallDiskStructure.TorusConstituents α.dom) (hT' : SmallDiskStructure.TorusConstituents α'.dom)
  {hA : GlueAdmissible α 𝒟 L ψ c k η} {hA' : GlueAdmissible α' 𝒟' L' ψ' c' k' η'}
  (hTσ : SmallDiskStructure.TorusConstituents (permutedMap σ α).dom)
  (hTσ' : SmallDiskStructure.TorusConstituents (permutedMap σ α').dom)

private theorem T_permuted_aux
    {hB : GlueAdmissible (permutedMap σ α) (renumberedDisks _ (range_permutedMarked σ α.dom) 𝒟) L ψ c k η}
    {hB' : GlueAdmissible (permutedMap σ α') (renumberedDisks _ (range_permutedMarked σ α'.dom) 𝒟') L' ψ' c' k' η'}
    (f : StableMap.Iso (gluedStableMap h0 h1 hβ hT hA) (gluedStableMap h0 h1 hβ' hT' hA'))
    (F : StableMap.Iso (gluedStableMap h0 h1 hβ hTσ hB) (gluedStableMap h0 h1 hβ' hTσ' hB'))
    (h : ∀ p p', f.φ.φ (𝒟.proj c p) = 𝒟'.proj c' p' → F.φ.φ ((renumberedDisks _ (range_permutedMarked σ α.dom) 𝒟).proj c p) =
        (renumberedDisks _ (range_permutedMarked σ α'.dom) 𝒟').proj c' p') (p : α.dom.S) :
    F.φ.T ((renumberedDisks _ (range_permutedMarked σ α.dom) 𝒟).proj c p) = f.φ.T (𝒟.proj c p) := by
  have h2 : (F.φ.φ : 𝒟.Glued c → 𝒟'.Glued c') = f.φ.φ := (glued_ext h).symm
  change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (F.φ.φ : 𝒟.Glued c → 𝒟'.Glued c') (𝒟.proj c p) = _
  rw [h2]; rfl

/-- **The derivative of the isomorphism `f^σ` is that of `f`.** -/
theorem T_permutedIso {𝒟σ : SmallDiskStructure (permutedMap σ α).dom} {𝒟σ' : SmallDiskStructure (permutedMap σ α').dom}
    {Lσ Lσ' : LocalAddition E Q} {ψσ : nodalPts α.dom → OpenPartialHomeomorph Q E}
    {ψσ' : nodalPts α'.dom → OpenPartialHomeomorph Q E} {cσ : PlumbingPar α.dom} {cσ' : PlumbingPar α'.dom}
    {kσ : AlmostComplexStructure E2 α.dom.S} {kσ' : AlmostComplexStructure E2 α'.dom.S} {ησ : Section E α.dom}
    {ησ' : Section E α'.dom} (e1 : 𝒟σ = renumberedDisks _ (range_permutedMarked σ α.dom) 𝒟) (e2 : Lσ = L) (e3 : ψσ = ψ)
    (e4 : cσ = c) (e5 : kσ = k) (e6 : ησ = η) (e1' : 𝒟σ' = renumberedDisks _ (range_permutedMarked σ α'.dom) 𝒟') (e2' : Lσ' = L')
    (e3' : ψσ' = ψ') (e4' : cσ' = c') (e5' : kσ' = k') (e6' : ησ' = η')
    {hB : GlueAdmissible (permutedMap σ α) 𝒟σ Lσ ψσ cσ kσ ησ} {hB' : GlueAdmissible (permutedMap σ α') 𝒟σ' Lσ' ψσ' cσ' kσ' ησ'}
    (f : StableMap.Iso (gluedStableMap h0 h1 hβ hT hA) (gluedStableMap h0 h1 hβ' hT' hA'))
    (F : StableMap.Iso (gluedStableMap h0 h1 hβ hTσ hB) (gluedStableMap h0 h1 hβ' hTσ' hB'))
    (h : ∀ p p', f.φ.φ (𝒟.proj c p) = 𝒟'.proj c' p' → F.φ.φ (𝒟σ.proj cσ p) = 𝒟σ'.proj cσ' p') (p : α.dom.S) :
    F.φ.T (𝒟σ.proj cσ p) = f.φ.T (𝒟.proj c p) := by
  subst e1 e2 e3 e4 e5 e6 e1' e2' e3' e4' e5' e6'
  exact T_permuted_aux σ h0 h1 hβ hβ' hT hT' hTσ hTσ' f F h p

end Glue

section Fam

open GoodData

variable {α α' : StableMap om m 3 (δ 0)} {D : GoodData α} {D' : GoodData α'} {o : NodeOrder α.dom} {o' : NodeOrder α'.dom}
  {β β' : ℝ → ℝ} {hβ : IsCutoff β} {hβ' : IsCutoff β'} (hT : SmallDiskStructure.TorusConstituents α.dom)
  (hT' : SmallDiskStructure.TorusConstituents α'.dom) (hTσ : SmallDiskStructure.TorusConstituents (permutedMap σ α).dom)
  (hTσ' : SmallDiskStructure.TorusConstituents (permutedMap σ α').dom) {q : D.params o hβ} {q' : D'.params o' hβ'}
  {J : AlmostComplexStructure E Q}

/-- The atlas of `D^σ`. -/
theorem atlas_permutedData : (permutedData σ D).A = renumberedAtlas D.A _ (range_permutedMarked σ α.dom) := rfl

/-- **The lifted family of `D^σ`**: `Ξ^σ(q, ξ) = Ξ(q, ξ)`. -/
theorem liftForm_permuted (w : D.Fu J 0) (p : α.dom.S) :
    liftForm (J := J) hTσ (permutedPar σ q) (permutedForms σ D J 0 w) (pr hTσ (permutedPar σ q) p) = liftForm (J := J) hT q w (pr hT q p) :=
  liftedForm_renumbered (range_permutedMarked σ α.dom) (disks_permutedData σ) (atlas_permutedData σ) (gl_permutedPar σ q) (str_permutedPar σ q)
    (addition_permutedData σ) (secOf_permutedPar σ q) (formOf_permutedForms σ D w) D.isGluingData (permutedData σ D).isGluingData
    hβ D.centre.smooth (agreesOn_str q) (agreesOn_str (permutedPar σ q)) p

private theorem T_permuted_fam (f : StableMap.Iso (fam hT q) (fam hT' q'))
    (F : StableMap.Iso (fam hTσ (permutedPar σ q)) (fam hTσ' (permutedPar σ q')))
    (h : ∀ p p', f.φ.φ (pr hT q p) = pr hT' q' p' →
      F.φ.φ (pr hTσ (permutedPar σ q) p) = pr hTσ' (permutedPar σ q') p') (p : α.dom.S) :
    F.φ.T (pr hTσ (permutedPar σ q) p) = f.φ.T (pr hT q p) :=
  T_permutedIso σ D.centre.pos (D.centre.lt 0) hβ hβ' hT hT' (hA := glueAdmissible q) (hA' := glueAdmissible q') hTσ hTσ'
    (hB := glueAdmissible (permutedPar σ q)) (hB' := glueAdmissible (permutedPar σ q'))
    (disks_permutedData σ) (addition_permutedData σ) (psi_permutedData σ) (toPlumbing_permutedPar σ q) (str_permutedPar σ q)
    (secOf_permutedPar σ q) (disks_permutedData σ) (addition_permutedData σ) (psi_permutedData σ) (toPlumbing_permutedPar σ q')
    (str_permutedPar σ q') (secOf_permutedPar σ q') f F h p

theorem T_permutedFamIso (f : StableMap.Iso (fam hT q) (fam hT' q')) (p : α.dom.S) :
    (permutedFamIso σ hT hT' hTσ hTσ' f).φ.T (pr hTσ (permutedPar σ q) p) = f.φ.T (pr hT q p) :=
  T_permuted_fam σ hT hT' hTσ hTσ' f _ (fun _ _ h => permutedFamIso_proj σ hT hT' hTσ hTσ' f h) p

/-- **The transitions on the fibres**: `(f^σ)_* = f_*`. -/
theorem fibreMap_permuted (hU : D.IsShort J) (hU' : D'.IsShort J) (f : StableMap.Iso (fam hT q) (fam hT' q')) (w : hatFibre J q 0)
    (w' : hatFibre J (permutedPar σ q) 0) (hw : w'.1 = permutedForms σ D J 0 w.1) :
    (GoodData.fibreMap hTσ hTσ' (isShort_permuted σ D J hU) (isShort_permuted σ D' J hU') (permutedFamIso σ hT hT' hTσ hTσ' f) w').1 =
      permutedForms σ D' J 0 (GoodData.fibreMap hT hT' hU hU' f w).1 := by
  refine (eq_fibreMap hTσ hTσ' _ _ (permutedFamIso σ hT hT' hTσ hTσ' f) (w := w')
    ((permutedForms_mem_hatFibre σ).2 (GoodData.fibreMap hT hT' hU hU' f w).2) ?_).symm
  funext ζ
  obtain ⟨p, hp, rfl⟩ := exists_pr hTσ ζ
  obtain ⟨p', hp', e⟩ := exists_pr hT' (f.φ.φ (pr hT q p))
  have h1 := congrFun (pullbackForm_fibreMap hT hT' hU hU' f w) (pr hT q p)
  have h2 : liftForm hTσ' (permutedPar σ q') (permutedForms σ D' J 0 (GoodData.fibreMap hT hT' hU hU' f w).1)
      ((permutedFamIso σ hT hT' hTσ hTσ' f).φ.φ (pr hTσ (permutedPar σ q) p)) =
        liftForm hT' q' (GoodData.fibreMap hT hT' hU hU' f w).1 (f.φ.φ (pr hT q p)) := by
    rw [permutedFamIso_proj σ hT hT' hTσ hTσ' f e.symm, ← e]
    exact liftForm_permuted σ hT' hTσ' _ p'
  have h3 : liftForm hTσ (permutedPar σ q) w'.1 (pr hTσ (permutedPar σ q) p) = liftForm hT q w.1 (pr hT q p) := by
    rw [hw]; exact liftForm_permuted σ hT hTσ w.1 p
  exact (congrArg₂ ContinuousLinearMap.comp h2 (T_permutedFamIso σ hT hT' hTσ hTσ' f p)).trans (h1.trans h3.symm)

end Fam

end GWMemoir.General
