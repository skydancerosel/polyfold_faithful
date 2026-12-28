import SFT.Invariance.UnionNearCentre

/-!
# Sections with given linearizations along a path which opens nodes

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 5.3, 8.1, 14 and 15.2; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (GAFA 2000), Section 1.8.

* **`UnionSetup.exists_forms_start`**: `L` and `L_k` are linearizations over `x` and over the parts which restrict to each other. There are compatible forms such that the sections along every path have the linearizations `L` and `L_k` at the start of the path.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

universe u

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle

section Transport

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {p p' : ChartPoint A.B (A.X.PObj.levelVal 1 x)} {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}}

theorem exists_reads_of_eq (h : p = p') (hL : ∃ S ∈ p.linSet f, Polyfold.SBLocalization.Reads p L S) : ∃ S ∈ p'.linSet f, Polyfold.SBLocalization.Reads p' L S := h ▸ hL

theorem reads_stabT_of_eq (h : p = p') (hf : A.B.IsScFredholmSection f) {S : A.Obj → A.W} (hS : A.B.IsScPlusSection S) (hz : IsZeroAt A.P (sectionAdd A.P f S) (A.X.PObj.levelVal 1 x)) (hL : Polyfold.SBLocalization.Reads p L (p.stabT hf hS hz)) : Polyfold.SBLocalization.Reads p' L (p'.stabT hf hS hz) := by
  subst h; exact hL

end Transport

section Near

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

/-- The relation of operators at the centre does not depend on the domain of the germ. -/
theorem UnionSetup.germ_related_of_subset {x : a.S.A.X.PObj.Level 1} {F : UnionSetup a x (Fin 3)} {U U' : Set (F.X.Var 0)} (G : F.GermDom U) (G' : F.GermDom U') (h : U' ⊆ U) {L : a.S.A.X.PObj.tangentFiber x →ₗ[ℝ] a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 x}} {Lb : ∀ k, a.S.A.X.PObj.tangentFiber (F.xb k) →ₗ[ℝ] a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 (F.xb k)}} (hr : (F.germ G).Related L Lb) : (F.germ G').Related L Lb := fun v α hα k β hβ =>
  hr v α (hα.trans (congrArg (fun D : F.X.Var 0 →L[ℝ] F.X.Sp 0 => D v) (scDeriv_of_subset G'.isOpen h G'.zero_mem G.smooth_g))) k β
    (hβ.trans (congrArg (fun D : F.X.Var 0 →L[ℝ] (F.Xb k).Sp 0 => D v) (scDeriv_of_subset G'.isOpen h G'.zero_mem (G.smooth_gb k))))

set_option maxHeartbeats 1600000 in
-- the types of the operators in the charts are large
/-- **Forms with the first order of given operators** at the parts which restrict to each other. -/
theorem UnionSetup.exists_forms_op (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hf : a.S.A.B.IsScFredholmSection a.F)
    {x : a.S.A.X.PObj.Level 1} {F : UnionSetup a x (Fin 3)} {U : Set (F.X.Var 0)} (G : F.GermDom U) (hi : range (F.e 0) ∩ range (F.e 1) = range (F.e 2)) (hyb : ∀ k, a.S.A.X.PObj.levelVal 1 (F.xb k) ∈ a.S.A.X.PObj.smoothSet)
    {Sb : ∀ k, ↥(F.cptb hyb k).T →L[ℝ] ↥(F.cptb hyb k).K} (hSb : ∀ k, Sb k ∈ (F.cptb hyb k).linSet a.F) (S₀ : F.X.Var 0 → F.X.Fm 0)
    (hS : ∀ k v, ∃ hv : scDeriv (E := F.X.Var) (F := (F.Xb k).Sp) U (F.gb k) 0 v ∈ (F.cptb hyb k).T, (show (F.Xb k).Fm 0 from (Sb k ⟨_, hv⟩).1) = F.resb k 0 (S₀ v)) :
    ∃ (U' : Set (F.X.Var 0)) (_ : F.GermDom U') (_ : U' ⊆ U) (Φ : F.Forms U'), ∀ k, IsScSmooth (E := F.X.Var) (F := (F.Xb k).Fm) U' (fun u => (F.Tb k).prin a.F (F.gb k u) - (F.Xb k).Fm.toBase 1 (Φ.eb k (F.gb k u))) ∧
      ∀ v (hv : scDeriv (E := F.X.Var) (F := (F.Xb k).Sp) U' (F.gb k) 0 v ∈ (F.cptb hyb k).T), scDeriv (E := F.X.Var) (F := (F.Xb k).Fm) U' (fun u => (F.Tb k).prin a.F (F.gb k u) - (F.Xb k).Fm.toBase 1 (Φ.eb k (F.gb k u))) 0 v = (show (F.Xb k).Fm 0 from (Sb k ⟨_, hv⟩).1) := by
  have h := UnionSetup.exists_forms (Sb := Sb) hi.symm G ha hf hyb hSb (fun k v => (hS k v).choose) fun k v => (hS k v).choose_spec
  obtain ⟨U', G', hsub, Φ', hΦ'⟩ := h
  refine ⟨U', G', hsub, Φ', fun k => ⟨(hΦ' k).1, fun v hv => ((hΦ' k).2 v).trans ?_⟩⟩
  obtain ⟨hv', h2⟩ := hS k v
  refine h2.symm.trans (congrArg (fun t : ↥(F.cptb hyb k).T => (show (F.Xb k).Fm 0 from (Sb k t).1)) (Subtype.ext ?_))
  exact (congrArg (fun D : F.X.Var 0 →L[ℝ] (F.Xb k).Sp 0 => D v) (scDeriv_of_subset G'.isOpen hsub G'.zero_mem (G.smooth_gb k))).symm

theorem UnionSetup.pointb_eq {x : a.S.A.X.PObj.Level 1} {F : UnionSetup a x (Fin 3)} {U : Set (F.X.Var 0)} (G : F.GermDom U) (hyb : ∀ k, a.S.A.X.PObj.levelVal 1 (F.xb k) ∈ a.S.A.X.PObj.smoothSet) (k : Fin 3) : (F.germ G).pointb hyb k = F.cptb hyb k := by
  delta VarGerm.pointb UnionSetup.cptb
  dsimp only [UnionSetup.germ]

set_option maxHeartbeats 1600000 in
-- the types of the operators in the charts are large
/-- The values of operators which are related along the germ, in the charts. -/
theorem UnionSetup.exists_res_of_related {x : a.S.A.X.PObj.Level 1} {F : UnionSetup a x (Fin 3)} {U : Set (F.X.Var 0)} (G : F.GermDom U) (hyb : ∀ k, a.S.A.X.PObj.levelVal 1 (F.xb k) ∈ a.S.A.X.PObj.smoothSet)
    {L : a.S.A.X.PObj.tangentFiber x →ₗ[ℝ] a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 x}} {Lb : ∀ k, a.S.A.X.PObj.tangentFiber (F.xb k) →ₗ[ℝ] a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 (F.xb k)}} (hrel : (F.germ G).Related L Lb) {Sb : ∀ k, ↥(F.cptb hyb k).T →L[ℝ] ↥(F.cptb hyb k).K} (hrSb : ∀ k, Polyfold.SBLocalization.Reads (F.cptb hyb k) (Lb k) (Sb k)) :
    ∃ S₀ : F.X.Var 0 → F.X.Fm 0, ∀ k v, ∃ hv : scDeriv (E := F.X.Var) (F := (F.Xb k).Sp) U (F.gb k) 0 v ∈ (F.cptb hyb k).T, (show (F.Xb k).Fm 0 from (Sb k ⟨_, hv⟩).1) = F.resb k 0 (S₀ v) := by
  choose α hα using fun v => exists_fiberCoord_scDeriv (F.germ G).isOpen (F.germ G).zero_mem (F.germ G).mem (F.germ G).smooth_g (F.germ G).maps_g (F.germ G).g_zero v
  choose β hβ using fun k v => exists_fiberCoord_scDeriv (F.germ G).isOpen (F.germ G).zero_mem ((F.germ G).memb k) ((F.germ G).smooth_gb k) ((F.germ G).maps_gb k) ((F.germ G).gb_zero k) v
  refine ⟨fun v => (F.germ G).c.fiberLin (F.germ G).mem (L (α v)), fun k v => ?_⟩
  have h1 := hrel v (α v) (hα v) k (β k v) (hβ k v)
  have h2 : chartVec (F.cptb hyb k).c.isChart (β k v).1 = scDeriv (E := F.X.Var) (F := (F.Xb k).Sp) U (F.gb k) 0 v := hβ k v
  have h3 : chartVec (F.cptb hyb k).c.isChart (β k v).1 ∈ (F.cptb hyb k).T := chartVec_mem_T (F.cptb hyb k) (congrArg (a.S.A.X.PObj.levelVal 1) (β k v).2)
  have h4 := hrSb k (β k v) ⟨_, h3⟩ rfl
  have key : ∀ w (hw : chartVec (F.cptb hyb k).c.isChart (β k v).1 = w), ∃ hv : w ∈ (F.cptb hyb k).T, (Sb k ⟨w, hv⟩).1 = ((F.cptb hyb k).c (Lb k (β k v)).1).2 := by
    rintro _ rfl
    exact ⟨h3, h4⟩
  obtain ⟨hv, h5⟩ := key _ h2
  exact ⟨hv, h5.trans h1.symm⟩

set_option maxHeartbeats 1600000 in
-- the types of the operators in the charts are large
/-- **The start of the path.** If the sections along a path have at the parts the linearizations `L_k`, then they have at the building the linearization `L`. -/
theorem UnionSetup.PathSections.reads_zero [ParacompactSpace ((Fin 1 → ℝ) × a.S.A.Obj)] [ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj))] (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hf : a.S.A.B.IsScFredholmSection a.F)
    {x : a.S.A.X.PObj.Level 1} {F : UnionSetup a x (Fin 3)} {U : Set (F.X.Var 0)} {G : F.GermDom U} {γ : F.X.OpenPath U} {Φ : F.Forms U} (s : UnionSetup.PathSections G γ Φ) (hys : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet) (hyb : ∀ k, a.S.A.X.PObj.levelVal 1 (F.xb k) ∈ a.S.A.X.PObj.smoothSet)
    {L : a.S.A.X.PObj.tangentFiber x →ₗ[ℝ] a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 x}} {Lb : ∀ k, a.S.A.X.PObj.tangentFiber (F.xb k) →ₗ[ℝ] a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 (F.xb k)}} (hrel : (F.germ G).Related L Lb) (hL : ∃ S ∈ ((UnionSetup.partGerm G ha hf.isScSmooth.1).point hys).linSet a.F, Polyfold.SBLocalization.Reads ((UnionSetup.partGerm G ha hf.isScSmooth.1).point hys) L S)
    (hzb : ∀ k, IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F (Polyfold.pullbackSlice (s.Sb k) 0)) (a.S.A.X.PObj.levelVal 1 (F.xb k)))
    (hb : ∀ k, Polyfold.SBLocalization.Reads ((UnionSetup.partGerm G ha hf.isScSmooth.1).pointb hyb k) (Lb k) (((UnionSetup.partGerm G ha hf.isScSmooth.1).pointb hyb k).stabT hf ((s.hSb k).pullbackSlice 0) (hzb k)))
    (hz : IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F (Polyfold.pullbackSlice s.S 0)) (a.S.A.X.PObj.levelVal 1 x)) :
    Polyfold.SBLocalization.Reads ((UnionSetup.partGerm G ha hf.isScSmooth.1).point hys) L (((UnionSetup.partGerm G ha hf.isScSmooth.1).point hys).stabT hf (s.hS.pullbackSlice 0) hz) := by
  obtain ⟨S, -, hS⟩ := hL
  let 𝔤 := UnionSetup.partGerm G ha hf.isScSmooth.1
  have hr : ∀ v k, 𝔤.res hys hyb k (S (𝔤.dg hys v)) = (𝔤.pointb hyb k).stabT hf ((s.hSb k).pullbackSlice 0) (hzb k) (𝔤.dgb hyb k v) := fun v k => congrFun (𝔤.related_chart hys hyb hrel (fun _ _ _ y => y.elim) hS hb v).1 k
  have h1 := UnionSetup.PathSections.stabT_zero ha hf hys hyb s (S := S) (Sb := fun k => (𝔤.pointb hyb k).stabT hf ((s.hSb k).pullbackSlice 0) (hzb k)) hr hz hzb
  have h2 : (𝔤.point hys).stabT hf (s.hS.pullbackSlice 0) hz = S := h1 fun _ => rfl
  rw [h2]
  exact hS

set_option maxHeartbeats 1600000 in
-- the types of the operators in the charts are large
/-- **Compatible forms whose sections have the given linearizations at the centre**, along every path. -/
theorem UnionSetup.exists_forms_start [ParacompactSpace ((Fin 1 → ℝ) × a.S.A.Obj)] [ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj))] (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hf : a.S.A.B.IsScFredholmSection a.F)
    {x : a.S.A.X.PObj.Level 1} {F : UnionSetup a x (Fin 3)} {U : Set (F.X.Var 0)} (G : F.GermDom U) (hi : range (F.e 0) ∩ range (F.e 1) = range (F.e 2)) (hys : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet) (hyb : ∀ k, a.S.A.X.PObj.levelVal 1 (F.xb k) ∈ a.S.A.X.PObj.smoothSet)
    {L : a.S.A.X.PObj.tangentFiber x →ₗ[ℝ] a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 x}} {Lb : ∀ k, a.S.A.X.PObj.tangentFiber (F.xb k) →ₗ[ℝ] a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 (F.xb k)}} (hrel : (F.germ G).Related L Lb) (hL : ∃ S ∈ ((F.germ G).point hys).linSet a.F, Polyfold.SBLocalization.Reads ((F.germ G).point hys) L S)
    (hLb : ∀ k, ∃ S ∈ ((F.germ G).pointb hyb k).linSet a.F, Polyfold.SBLocalization.Reads ((F.germ G).pointb hyb k) (Lb k) S) :
    ∃ (U' : Set (F.X.Var 0)) (G' : F.GermDom U') (_ : U' ⊆ U) (Φ : F.Forms U'), ∀ (γ : F.X.OpenPath U') (s : UnionSetup.PathSections G' γ Φ),
      (∀ hz : IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F (Polyfold.pullbackSlice s.S 0)) (a.S.A.X.PObj.levelVal 1 x), Polyfold.SBLocalization.Reads ((F.germ G').point hys) L (((F.germ G').point hys).stabT hf (s.hS.pullbackSlice 0) hz)) ∧
      ∀ k (hz : IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F (Polyfold.pullbackSlice (s.Sb k) 0)) (a.S.A.X.PObj.levelVal 1 (F.xb k))), Polyfold.SBLocalization.Reads ((F.germ G').pointb hyb k) (Lb k) (((F.germ G').pointb hyb k).stabT hf ((s.hSb k).pullbackSlice 0) hz) := by
  choose Sb hSb hrSb using fun k => exists_reads_of_eq (UnionSetup.pointb_eq G hyb k) (hLb k)
  obtain ⟨S₀, hS₀⟩ := UnionSetup.exists_res_of_related G hyb hrel hrSb
  obtain ⟨U', G', hsub, Φ', hΦ'⟩ := UnionSetup.exists_forms_op ha hf G hi hyb hSb S₀ hS₀
  refine ⟨U', G', hsub, Φ', fun γ s => ?_⟩
  have z0b : ∀ k, IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F (Polyfold.pullbackSlice (s.Sb k) 0)) (a.S.A.X.PObj.levelVal 1 (F.xb k)) := fun k => UnionSetup.pathPtb_zero G' γ k (q := 0) le_rfl ▸ s.isZeroAt_b ha hf.isScSmooth.1 k ⟨le_rfl, zero_le_one⟩
  have t0b : ∀ k (hz : IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F (Polyfold.pullbackSlice (s.Sb k) 0)) (a.S.A.X.PObj.levelVal 1 (F.xb k))), Polyfold.SBLocalization.Reads ((F.germ G').pointb hyb k) (Lb k) (((F.germ G').pointb hyb k).stabT hf ((s.hSb k).pullbackSlice 0) hz) := fun k hz =>
    reads_stabT_of_eq (UnionSetup.pointb_eq G' hyb k).symm hf _ hz ((s.stabT_b_zero ha hf hyb hz (hΦ' k).1 (hΦ' k).2).symm ▸ hrSb k)
  exact ⟨fun hz => s.reads_zero ha hf hys hyb (UnionSetup.germ_related_of_subset G G' hsub hrel) hL z0b (fun k => t0b k _) hz, t0b⟩

end Near

end SFT
