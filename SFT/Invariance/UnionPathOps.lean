import SFT.Invariance.UnionNearForms

/-!
# Linearizations along a path which opens nodes

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14 and 15.2; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (GAFA 2000), Section 1.8.

* `UnionSetup.PathOps`: linearizations over the objects `g(u(t))` and over their parts, which restrict to each other and start at given operators.
* **`UnionSetup.nonempty_pathOps`**: they exist for all linearizations over `x` and over its parts which restrict to each other. The building over `x` can have nodes; the buildings over `g(u(t))`, `t > 0`, have none.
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

section Extend

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1}

/-- The linearization of `f + S`, as an operator `T_xX → W_x`; it is defined if `S` satisfies `(f + S)(x) = 0`. -/
theorem exists_op_stabT (hf : A.B.IsScFredholmSection f) (p : ChartPoint A.B (A.X.PObj.levelVal 1 x)) {S : A.Obj → A.W} (hS : A.B.IsScPlusSection S) {P : Prop} (hz : P → IsZeroAt A.P (sectionAdd A.P f S) (A.X.PObj.levelVal 1 x)) :
    ∃ L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}, ∀ h : P, Polyfold.SBLocalization.Reads p L (p.stabT hf hS (hz h)) := by
  by_cases h : P
  · exact (exists_op_reads p (p.stabT hf hS (hz h))).imp fun L' h1 _ => h1
  · exact ⟨0, fun h1 => absurd h1 h⟩

end Extend

section Near

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

set_option maxHeartbeats 1600000 in
-- the types of the operators in the charts are large
/-- The relation of operators at `x' = g(u₀)` does not depend on the domain of the germ. -/
theorem UnionSetup.related_shift_of_subset {x : a.S.A.X.PObj.Level 1} {F : UnionSetup a x (Fin 3)} {U U' : Set (F.X.Var 0)} (G : F.GermDom U) (G' : F.GermDom U') (h : U' ⊆ U) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F)
    {u₀ : F.X.Var 0} (hu : u₀ ∈ U) (hu' : u₀ ∈ U') (h₀ : u₀ ∈ F.X.Var.smooth) {x' : a.S.A.X.PObj.Level 1} (hx : a.S.A.X.PObj.levelVal 1 x' = (F.germ G).pt u₀) {xb' : Fin 3 → a.S.A.X.PObj.Level 1} (hxb : ∀ k, a.S.A.X.PObj.levelVal 1 (xb' k) = (F.germ G).ptb k u₀)
    (hx' : a.S.A.X.PObj.levelVal 1 x' = (F.germ G').pt u₀) (hxb' : ∀ k, a.S.A.X.PObj.levelVal 1 (xb' k) = (F.germ G').ptb k u₀) {L : a.S.A.X.PObj.tangentFiber x' →ₗ[ℝ] a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 x'}} {Lb : ∀ k, a.S.A.X.PObj.tangentFiber (xb' k) →ₗ[ℝ] a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 (xb' k)}}
    (hr : (UnionSetup.partShift G' hu' hx' hxb' ha hF h₀).toVarGerm.Related L Lb) : (UnionSetup.partShift G hu hx hxb ha hF h₀).toVarGerm.Related L Lb := by
  have hU : ∀ {W : Set (F.X.Var 0)}, IsOpen W → IsOpen {u | u₀ + u ∈ W} := fun hW => hW.preimage (continuous_const.add continuous_id)
  have h0 : (0 : F.X.Var 0) ∈ {u | u₀ + u ∈ U'} := (congrArg (· ∈ U') (add_zero u₀)).mpr hu'
  have hsub : {u | u₀ + u ∈ U'} ⊆ {u | u₀ + u ∈ U} := fun u hu => h hu
  have e1 := scDeriv_of_subset (hU G'.isOpen) hsub h0 (UnionSetup.partShift G hu hx hxb ha hF h₀).smooth_g
  have e2 := fun k => scDeriv_of_subset (hU G'.isOpen) hsub h0 ((UnionSetup.partShift G hu hx hxb ha hF h₀).smooth_gb k)
  intro v α hα k β hβ
  exact hr v α (hα.trans (congrArg (fun D : F.X.Var 0 →L[ℝ] F.X.Sp 0 => D v) e1.symm)) k β (hβ.trans (congrArg (fun D : F.X.Var 0 →L[ℝ] (F.Xb k).Sp 0 => D v) (e2 k).symm))

/-- The germ of the variations at the object `g(u(t))` of the path. -/
abbrev UnionSetup.germAt (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hs : IsSection a.S.A.P a.F) {x : a.S.A.X.PObj.Level 1} {F : UnionSetup a x (Fin 3)} {U : Set (F.X.Var 0)} (G : F.GermDom U) (γ : F.X.OpenPath U) (t : ℝ) : PartGerm a.S.A a.F (UnionSetup.pathLvl G γ (ptL t)) (fun k => UnionSetup.pathLvlb G γ k (ptL t)) fun _ : Empty => ScBanach.const ℝ :=
  UnionSetup.partShift G (γ.u_mem t) (x' := UnionSetup.pathLvl G γ (ptL t)) rfl (xb' := fun k => UnionSetup.pathLvlb G γ k (ptL t)) (fun _ => rfl) ha hs (γ.u_smooth F.smooth_center t)

/-- The chart point at the object `g(u(t))`. -/
abbrev UnionSetup.ptAt (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hs : IsSection a.S.A.P a.F) {x : a.S.A.X.PObj.Level 1} {F : UnionSetup a x (Fin 3)} {U : Set (F.X.Var 0)} (G : F.GermDom U) (γ : F.X.OpenPath U) (t : ℝ) : ChartPoint a.S.A.B (a.S.A.X.PObj.levelVal 1 (UnionSetup.pathLvl G γ (ptL t))) := (UnionSetup.germAt ha hs G γ t).point (UnionSetup.pathPt_mem_smooth G γ (ptL t))

/-- The chart point at the part `g_k(u(t))`. -/
abbrev UnionSetup.ptbAt (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hs : IsSection a.S.A.P a.F) {x : a.S.A.X.PObj.Level 1} {F : UnionSetup a x (Fin 3)} {U : Set (F.X.Var 0)} (G : F.GermDom U) (γ : F.X.OpenPath U) (t : ℝ) (k : Fin 3) : ChartPoint a.S.A.B (a.S.A.X.PObj.levelVal 1 (UnionSetup.pathLvlb G γ k (ptL t))) := (UnionSetup.germAt ha hs G γ t).pointb (fun k => UnionSetup.pathPtb_mem_smooth G γ k (ptL t)) k

variable [ParacompactSpace ((Fin 1 → ℝ) × a.S.A.Obj)] [ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj))]

set_option genInjectivity false in
set_option maxHeartbeats 1600000 in
-- the types of the operators in the charts are large
/-- **Linearizations along the path `g(u(β(q)))`** which start at given operators `L`, `L_k` and are related. -/
structure UnionSetup.PathOps (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hf : a.S.A.B.IsScFredholmSection a.F) {x : a.S.A.X.PObj.Level 1} {F : UnionSetup a x (Fin 3)} {U : Set (F.X.Var 0)} (G : F.GermDom U) (γ : F.X.OpenPath U)
    (L : a.S.A.X.PObj.tangentFiber x →ₗ[ℝ] a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 x}) (Lb : ∀ k, a.S.A.X.PObj.tangentFiber (F.xb k) →ₗ[ℝ] a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 (F.xb k)}) where
  β : ℝ → ℝ
  near : ∀ᶠ t in 𝓝 (0 : ℝ), β t = t
  smooth : (rnPolyfold 1).IsScSmoothMap a.S.A.X.PObj fun q => a.S.A.X.PObj.levelVal 1 (UnionSetup.pathLvl G γ (ptL (β (q 0))))
  smoothb : ∀ k, (rnPolyfold 1).IsScSmoothMap a.S.A.X.PObj fun q => a.S.A.X.PObj.levelVal 1 (UnionSetup.pathLvlb G γ k (ptL (β (q 0))))
  zero : UnionSetup.pathLvl G γ (ptL (β ((0 : Fin 1 → ℝ) 0))) = x
  zerob : ∀ k, UnionSetup.pathLvlb G γ k (ptL (β ((0 : Fin 1 → ℝ) 0))) = F.xb k
  S : (Fin 1 → ℝ) × a.S.A.Obj → pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj)
  Sb : Fin 3 → (Fin 1 → ℝ) × a.S.A.Obj → pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj)
  hS : (a.S.A.B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) a.S.A.X.PObj)).IsScPlusSection S
  hSb : ∀ k, (a.S.A.B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) a.S.A.X.PObj)).IsScPlusSection (Sb k)
  hq : ∀ q, a.S.A.B.IsScPlusSection (Polyfold.pullbackSlice S q)
  hqb : ∀ k q, a.S.A.B.IsScPlusSection (Polyfold.pullbackSlice (Sb k) q)
  z : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F (Polyfold.pullbackSlice S q)) (a.S.A.X.PObj.levelVal 1 (UnionSetup.pathLvl G γ (ptL (β (q 0)))))
  zb : ∀ k, ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F (Polyfold.pullbackSlice (Sb k) q)) (a.S.A.X.PObj.levelVal 1 (UnionSetup.pathLvlb G γ k (ptL (β (q 0)))))
  start : ∃ p₀ : ChartPoint a.S.A.B (a.S.A.X.PObj.levelVal 1 x), ∀ hz : IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F (Polyfold.pullbackSlice S 0)) (a.S.A.X.PObj.levelVal 1 x), Polyfold.SBLocalization.Reads p₀ L (p₀.stabT hf (hq 0) hz)
  startb : ∀ k, ∃ p₀ : ChartPoint a.S.A.B (a.S.A.X.PObj.levelVal 1 (F.xb k)), ∀ hz : IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F (Polyfold.pullbackSlice (Sb k) 0)) (a.S.A.X.PObj.levelVal 1 (F.xb k)), Polyfold.SBLocalization.Reads p₀ (Lb k) (p₀.stabT hf (hqb k 0) hz)
  op : ∀ q : Fin 1 → ℝ, a.S.A.X.PObj.tangentFiber (UnionSetup.pathLvl G γ (ptL (β (q 0)))) →ₗ[ℝ] a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 (UnionSetup.pathLvl G γ (ptL (β (q 0))))}
  opb : ∀ k, ∀ q : Fin 1 → ℝ, a.S.A.X.PObj.tangentFiber (UnionSetup.pathLvlb G γ k (ptL (β (q 0)))) →ₗ[ℝ] a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 (UnionSetup.pathLvlb G γ k (ptL (β (q 0))))}
  reads : ∀ q (h : q ∈ Icc (0 : Fin 1 → ℝ) 1), Polyfold.SBLocalization.Reads (UnionSetup.ptAt ha hf.isScSmooth.1 G γ (β (q 0))) (op q) ((UnionSetup.ptAt ha hf.isScSmooth.1 G γ (β (q 0))).stabT hf (hq q) (z q h))
  readsb : ∀ k q (h : q ∈ Icc (0 : Fin 1 → ℝ) 1), Polyfold.SBLocalization.Reads (UnionSetup.ptbAt ha hf.isScSmooth.1 G γ (β (q 0)) k) (opb k q) ((UnionSetup.ptbAt ha hf.isScSmooth.1 G γ (β (q 0)) k).stabT hf (hqb k q) (zb k q h))
  related : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, (UnionSetup.germAt ha hf.isScSmooth.1 G γ (β (q 0))).toVarGerm.Related (op q) fun k => opb k q

set_option maxHeartbeats 3200000 in
-- the types of the operators in the charts are large
/-- **Such linearizations exist** for all linearizations `L`, `L_k` which are related along the germ. -/
theorem UnionSetup.nonempty_pathOps (hbump : a.S.A.X.PObj.AdmitsBumpFunctions) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hf : a.S.A.B.IsScFredholmSection a.F)
    {x : a.S.A.X.PObj.Level 1} {F : UnionSetup a x (Fin 3)} {U : Set (F.X.Var 0)} (G : F.GermDom U) (γ : F.X.OpenPath U) (hi : range (F.e 0) ∩ range (F.e 1) = range (F.e 2)) (hys : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet) (hyb : ∀ k, a.S.A.X.PObj.levelVal 1 (F.xb k) ∈ a.S.A.X.PObj.smoothSet)
    {L : a.S.A.X.PObj.tangentFiber x →ₗ[ℝ] a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 x}} {Lb : ∀ k, a.S.A.X.PObj.tangentFiber (F.xb k) →ₗ[ℝ] a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 (F.xb k)}} (hrel : (F.germ G).Related L Lb) (hL : ∃ S ∈ ((F.germ G).point hys).linSet a.F, Polyfold.SBLocalization.Reads ((F.germ G).point hys) L S)
    (hLb : ∀ k, ∃ S ∈ ((F.germ G).pointb hyb k).linSet a.F, Polyfold.SBLocalization.Reads ((F.germ G).pointb hyb k) (Lb k) S) : Nonempty (UnionSetup.PathOps ha hf G γ L Lb) := by
  have hs : IsSection a.S.A.P a.F := hf.isScSmooth.1
  obtain ⟨U', G', hsub, Φ', hst⟩ := UnionSetup.exists_forms_start ha hf G hi hys hyb hrel hL hLb
  obtain ⟨β, b1, b2, b3, b4, b5⟩ := γ.exists_stop F.smooth_center G'.isOpen G'.zero_mem
  let γ' : F.X.OpenPath U' := γ.reparam b1 b2 b3 b4
  obtain ⟨s⟩ := UnionSetup.nonempty_pathSections G' γ' Φ' hbump hf.isScSmooth
  obtain ⟨st, stb⟩ := hst γ' s
  have hz : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F (Polyfold.pullbackSlice s.S q)) (a.S.A.X.PObj.levelVal 1 (UnionSetup.pathLvl G γ (ptL (β (q 0))))) := fun q h => s.isZeroAt ha hs h
  have hzb : ∀ k, ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F (Polyfold.pullbackSlice (s.Sb k) q)) (a.S.A.X.PObj.levelVal 1 (UnionSetup.pathLvlb G γ k (ptL (β (q 0))))) := fun k q h => s.isZeroAt_b ha hs k h
  choose Lq hLq using fun q : Fin 1 → ℝ => exists_op_stabT hf (UnionSetup.ptAt ha hs G γ (β (q 0))) (s.hS.pullbackSlice q) (hz q)
  choose Lqb hLqb using fun k (q : Fin 1 → ℝ) => exists_op_stabT hf (UnionSetup.ptbAt ha hs G γ (β (q 0)) k) ((s.hSb k).pullbackSlice q) (hzb k q)
  have hrel' : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, (UnionSetup.germAt ha hf.isScSmooth.1 G γ (β (q 0))).toVarGerm.Related (Lq q) fun k => Lqb k q := fun q h => by
    have h1 := s.related ha hf h (x' := UnionSetup.pathLvl G γ (ptL (β (q 0)))) rfl (xb' := fun k => UnionSetup.pathLvlb G γ k (ptL (β (q 0)))) (fun _ => rfl) (UnionSetup.pathPt_mem_smooth G γ _) (fun k => UnionSetup.pathPtb_mem_smooth G γ k _) (hz q h) (fun k => hzb k q h) (hLq q h) fun k => hLqb k q h
    exact UnionSetup.related_shift_of_subset G G' hsub ha hs (γ.u_mem _) (γ'.u_mem _) (γ.u_smooth F.smooth_center _) rfl (fun _ => rfl) rfl (fun _ => rfl) h1
  exact ⟨{
    β := β
    near := b5
    smooth := UnionSetup.isScSmoothMap_pathPt G' γ'
    smoothb := fun k => UnionSetup.isScSmoothMap_pathPtb G' γ' k
    zero := Subtype.ext (UnionSetup.pathPt_zero G' γ' (q := 0) le_rfl)
    zerob := fun k => Subtype.ext (UnionSetup.pathPtb_zero G' γ' k (q := 0) le_rfl)
    S := s.S
    Sb := s.Sb
    hS := s.hS
    hSb := s.hSb
    hq := fun q => s.hS.pullbackSlice q
    hqb := fun k q => (s.hSb k).pullbackSlice q
    z := hz
    zb := hzb
    start := ⟨_, st⟩
    startb := fun k => ⟨_, stb k⟩
    op := Lq
    opb := Lqb
    reads := hLq
    readsb := hLqb
    related := hrel' }⟩

end Near

end SFT
