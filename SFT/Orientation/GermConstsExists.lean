import SFT.Orientation.GermConsts

/-!
# The constants at the interface of a floor germ exist

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

* **`nonempty_floorConsts`**: for constants `b₀` of the centre with the properties `IsCentreCsts`, the data `FloorConsts` exist, for all orders of the ends.
* **`GermFloors.nonempty_germConsts`**: the data `GermConsts` exist, for every choice of `GermFloors` and `GermNeck` at a floor germ and all orders of the ends.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option genInjectivity false
set_option genSizeOf false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open SFT.Fredholm (Ambient SmLoop SumV sumCS sumSmLoop kerLoops)
open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation SFT.Orientation.NeckSurf Building Polyfold.SBLocalization ChartTriv

attribute [local instance 2000] completeSpace_kerLoops
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finParts Perturbation.marksFintype

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

section Floors

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} [IsEmpty (FloorNode X.B)] {m : ℕ}

set_option maxHeartbeats 20000000 in
-- the statement contains the spaces of sections and forms of both floors with all their instances
/-- **The constants of the necks on the two floors exist**, for every chart at a building with two floors and without nodes in a floor. -/
theorem nonempty_floorConsts [∀ i, Unique {k // X.isUpper k = i}] {𝒪 : OrbitData (endSystem δ X.hB).free J X.B.a X.B.u} {d : WeightSelector J} {𝔉 : OrbitFrames d 2} (hU : ∀ i, (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) i).Uses 𝔉 0)
    (e : Fin m ≃ Pr X.B) {L : Fin m → SmLoop (SumV (GWMemoir.StdE (n - 1)))} [∀ j, FiniteDimensional ℝ (kerLoops (sumCS (stdCS (n - 1))) (L j).1)] (Θ : Bool → Fin m → (mapBundle 𝒜 h.free).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 X.B.a X.B.u))
    {L₀ : Fin m → SmLoop (GWMemoir.StdE (n - 1))} (hL : L = fun j => sumSmLoop (L₀ j)) (h0 : ∀ j, (0 : ℝ) ∉ SFT.specSet (SFT.Fredholm.asymOp (stdCS (n - 1)) (L₀ j).1))
    (b₀ : X.Srf.S → Csts (fun _ => sumCS (stdCS (n - 1))) L →ₗ[ℝ] ℝ × (Fin X.N → ℝ)) (c₀ : Csts (fun _ => sumCS (stdCS (n - 1))) L →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0)
    (D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u) {𝒲 : DomainVar X.Srf.j {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} X.𝓕.DefPar} (hs : 𝒲.IsDivided X.floorPart) (p : ∀ i, (X.floorPart.surf i).S)
    {Y : Bool → Type} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)] (cc : ∀ i, ConstraintCut (partConV 𝒜 h D₀ 𝒲 i) (Y i)) {l : ∀ i, List (X.floorPart.sys i).Γ} (hl : ∀ i, (l i).Nodup) (hl' : ∀ i y, y ∈ l i)
    {pts : ∀ i, Fin m → (X.floorPart.sys i).Γ} {c : ∀ i, Csts (fun _ => sumCS (stdCS (n - 1))) L →L[ℝ] PartForm 𝒜 h i} (hb : IsCentreCsts 𝒪 Θ pts b₀ c) (inj : ∀ i, Injective (pts i)) (mem : ∀ i y, X.floorIface i y ↔ ∃ j, pts i j = y) (val : ∀ i j, X.floorPart.val i (pts i j).1 = (nbΓ e (!i) j).1)
    (form : ∀ i k z, (mapBundle 𝒜 (X.floorPart.restr_map h i)).ev le_rfl 0 z (c i k) = (mapBundle 𝒜 h.free).ev le_rfl 0 (X.floorPart.val i z) (c₀ k)) :
    Nonempty (FloorConsts hU e Θ hL h0 b₀ c₀ D₀ hs p cc hl hl') :=
  have hτ := fun i => Orientation.exists_shiftOr {k // X.isUpper k = i}
  have key := hb.exists_partCsts (D₀ := D₀) (p := p) (hs := hs) (pF := X.floorIface) inj mem val hL h0 cc (fun i => (hτ i).choose) hU hl hl'
  have k := key.choose_spec.choose_spec
  have k7 := k.2.2.2.2.2.2
  have hα := exists_centreSec (𝒜 := 𝒜) (h := h)
  ⟨{ pts := pts, c := c, inj := inj, mem := mem, val := val, form := form, centre := hb
     S := key.choose
     ζ := key.choose_spec.choose
     coord := k.1
     S_zero := k.2.1
     reps := k.2.2.1
     ζ_upp := k.2.2.2.1
     ζ_low := k.2.2.2.2.1
     ζ_or := k.2.2.2.2.2.1
     op_eq := fun i => (k7 i).1
     split := fun i =>
      { s := (k7 i).2.choose_spec.choose
        τ := (hτ i).choose
        ext := (k7 i).2.choose
        is := ⟨(k7 i).2.choose_spec.choose_spec.choose, (k7 i).2.choose_spec.choose_spec.choose_spec.1, (hτ i).choose_spec, (k7 i).2.choose_spec.choose_spec.choose_spec.2⟩ }
     α := hα.choose
     α_eq := hα.choose_spec }⟩

end Floors

variable {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0}
  {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {x : a.S.A.Obj} {T : ChartTriv a x}
  {𝔠 : GermChart T 𝔉 hv hu M d d'} {hx : x ∈ a.S.A.X.PObj.smoothSet} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F}

set_option maxHeartbeats 20000000 in
/-- **The common choice exists**: over every `GermFloors` and `GermNeck` at a floor germ and for all orders `l i` of the ends. -/
theorem GermFloors.nonempty_germConsts {𝔣 : GermFace 𝔠 hx hF} (𝔩 : GermFloors 𝔣) (𝔫 : GermNeck 𝔠 𝔣.𝒜) [IsEmpty (FloorNode T.i.X.B)] [∀ i, Unique {k // T.i.X.isUpper k = i}] {l : ∀ i, List (T.i.X.floorPart.sys i).Γ} (hl : ∀ i, (l i).Nodup) (hl' : ∀ i y, y ∈ l i) : Nonempty (GermConsts 𝔩 𝔫 hl hl') := by
  obtain ⟨pts, c, h1, h2, h3, h4, h5⟩ := exists_isCentreCsts (h := 𝔠.map) 𝔠.top 𝔫.e 𝔠.pairs 𝔫.fitted 𝔫.isMarked 𝔫.near 𝔫.smooth 𝔫.off 𝔫.form
  exact nonempty_floorConsts _ _ _ _ _ _ _ _ _ _ _ _ _ h5 h1 h2 h3 h4

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["nonempty_floorConsts", "nonempty_germConsts"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
