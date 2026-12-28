import SFT.Orientation.GermFloors
import SFT.Orientation.CentreCsts
import SFT.Orientation.NeckChartStab
import SFT.Orientation.CentreStab

/-!
# The constants of the necks at a floor germ

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

* `GermNeck`: the frames at the pairs of nodal points, and the extension `b₀` of the constants of the necks to the building at the centre. **`GermChart.nonempty_germNeck`**: they exist. They are data of `exists_glued_chart_read`; so data which are obtained from that theorem, for the coordinates `μ` of the chart, form such a structure too.
* `GermNeck.loops_eq`, `GermNeck.zero_notMem`: the loops of the frames are those of the orbit data.
* `ChartData.floorIface`: the punctures of a part which belong to the interface.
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

/-- The orientation of the shift of one floor which `ℝ^I ≅ ℝ` carries to `lineK`. -/
theorem Orientation.exists_shiftOr (I : Type) [Fintype I] [Unique I] : ∃ τ : Or (Orientation.zK (I → ℝ)), conjOr (ContinuousLinearEquiv.funUnique I ℝ ℝ) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) τ = Orientation.lineK := by
  refine ⟨conjOr (ContinuousLinearEquiv.funUnique I ℝ ℝ).symm (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) Orientation.lineK, ?_⟩
  have h : ∀ v, (Orientation.zK ℝ).1 (ContinuousLinearEquiv.refl ℝ ℝ v) = ContinuousLinearEquiv.refl ℝ PUnit.{1} ((Orientation.zK ℝ).1 v) := fun _ => rfl
  rw [conjOr_conjOr_congr _ _ h (fun v => (ContinuousLinearEquiv.funUnique I ℝ ℝ).apply_symm_apply v) fun _ => rfl]
  exact conjOr_refl h _

/-- The punctures of the part `i` which belong to the interface. -/
def ChartData.floorIface (X : ChartData δ) (i : Bool) (y : (X.floorPart.sys i).Γ) : Prop := X.floorPart.val i y.1 ∉ X.B.neg ∪ X.B.pos

instance (X : ChartData δ) (i : Bool) : DecidablePred (X.floorIface i) := Classical.decPred _

instance (X : ChartData δ) (i : Bool) : DecidableEq (X.floorPart.sys i).Γ := Classical.decEq _

variable {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0}
  {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {x : a.S.A.Obj} {T : ChartTriv a x}

/-- The orbit data at all punctures of the building at the centre. -/
abbrev GermChart.orb (𝔠 : GermChart T 𝔉 hv hu M d d') : OrbitData (endSystem δ T.i.X.hB) J T.i.X.B.a T.i.X.B.u :=
  haveI := 𝔠.noNode
  𝔠.𝒪.ofEq (endSystem_free_eq T.i.X)

theorem GermChart.orb_uses (𝔠 : GermChart T 𝔉 hv hu M d d') (i : Bool) : (T.i.X.floorPart.orbits 𝔠.orb i).Uses 𝔉 0 :=
  haveI := 𝔠.noNode
  (OrbitData.ofEq_uses (endSystem_free_eq T.i.X) 𝔠.uses).part i

variable {𝔠 : GermChart T 𝔉 hv hu M d d'} {hx : x ∈ a.S.A.X.PObj.smoothSet} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F}

/-! ## The constants of the necks at the centre -/

/-- **The frames at the pairs of nodal points and the constants of the necks at the centre**, for an ambient structure `𝒜`. `e` numbers the pairs, `F j` are the frames at the pair `j`, which belong to the coordinates `μ` of the chart `𝔠`; `b₀ k` is a field on the building which is the constant loop `k` near the punctures of the pairs, and `c₀ k` is its form. -/
structure GermNeck (𝔠 : GermChart T 𝔉 hv hu M d d') (𝒜 : Ambient J (emC T.i.X.L)) where
  m : ℕ
  e : Fin m ≃ Pr T.i.X.B
  F : ∀ j, PairFrameAt 𝒜 𝔠.map j
  fitted : ∀ j, IsFitted 𝒜 𝔠.map (F j)
  isMarked : IsMarked 𝔠.μ F
  b₀ : (NodedSurface.sigma T.i.X.Y).S → NeckSurf.Csts (fun _ : Fin m => sumCS (stdCS (n - 1))) (fun i => (F (e i)).S) →ₗ[ℝ] ℝ × (Fin T.i.X.N → ℝ)
  c₀ : NeckSurf.Csts (fun _ : Fin m => sumCS (stdCS (n - 1))) (fun i => (F (e i)).S) →L[ℝ] (((mapBundle 𝒜 𝔠.map.free).sp 2 le_rfl) 0)
  R₀ : ℝ
  near : ∀ k b i, ∀ p : ℝ × ℝ, R₀ - 6 < p.1 → expPolar p ∈ (nbF e F b i).φ.target → b₀ ((NodedSurface.sigma T.i.X.Y).polar (nbF e F b i).φ p) k = (nbF e F b i).Λ ((NodedSurface.sigma T.i.X.Y).polar (nbF e F b i).φ p) ((k i).1 (tt b p.2 : AddCircle (1 : ℝ)))
  form : ∀ k y, (mapBundle 𝒜 𝔠.map.free).ev le_rfl 0 y (c₀ k) = (mapBundle 𝒜 𝔠.map.free).cr (mapTerm 𝒜 T.i.X.B.a T.i.X.B.u) (fun z => b₀ z k) y
  smooth : ∀ k, ∀ y ∉ (endSystem δ T.i.X.hB).free.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin T.i.X.N → ℝ)) ∞ (fun y => b₀ y k) y ∧ (mapBundle 𝒜 𝔠.map.free).P y (b₀ y k) = b₀ y k
  off : ∀ x ∈ (endSystem δ T.i.X.hB).free.pts, (∀ b i, x ≠ (nbF e F b i).x) → ∀ᶠ y in 𝓝 x, ∀ k, b₀ y k = 0

set_option maxHeartbeats 1600000 in
/-- **These data exist** for every chart `𝔠` and every ambient structure. -/
theorem GermChart.nonempty_germNeck (𝔠 : GermChart T 𝔉 hv hu M d d') (𝒜 : Ambient J (emC T.i.X.L)) : Nonempty (GermNeck 𝔠 𝒜) := by
  have : Finite (Pr T.i.X.B) := by unfold Pr; infer_instance
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Pr T.i.X.B)
  have : Nonempty (NodedSurface.sigma T.i.X.Y).S := (𝔠.level 0).nontrivial 0 (Nat.zero_le _) |>.nonempty
  obtain ⟨F, h1, h2, h3⟩ := exists_glued_chart_read 𝒜 𝔠.map 𝔠.μ 𝔠.level e.symm
  obtain ⟨ρ, θ, hM⟩ := exists_neckMatrix
  obtain ⟨b₀, c₀, R₀, k1, k2, k3, k4, -⟩ := h3 hM fun i => isAverage_avgL (F (e.symm i)).S.2.2
  exact ⟨⟨m, e.symm, F, h1, h2, b₀, c₀, R₀, k1, k2, k3, k4⟩⟩

namespace GermNeck

variable {𝒜 : Ambient J (emC T.i.X.L)} (𝔫 : GermNeck 𝔠 𝒜)

/-- The constants of the necks. -/
abbrev K : Type := NeckSurf.Csts (fun _ : Fin 𝔫.m => sumCS (stdCS (n - 1))) (fun i => (𝔫.F (𝔫.e i)).S)

/-- The loops of matrices at the pairs, from the frames `𝔉`. -/
def loops (i : Fin 𝔫.m) : SmLoop (GWMemoir.StdE (n - 1)) := 𝔉.loop (𝔠.𝒪.at_ (nbΓ 𝔫.e true i))

theorem loops_eq : (fun i => (𝔫.F (𝔫.e i)).S) = fun i => sumSmLoop (𝔫.loops i) :=
  have := 𝔠.noNode
  𝔠.pairs.loops_eq 𝔫.e 𝔫.isMarked 𝔠.uses

theorem zero_notMem (i : Fin 𝔫.m) : (0 : ℝ) ∉ SFT.specSet (SFT.Fredholm.asymOp (stdCS (n - 1)) (𝔫.loops i).1) := zero_notMem_loop 𝔉 _

end GermNeck

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["GermNeck", "nonempty_germNeck", "loops_eq", "zero_notMem", "exists_shiftOr", "orb", "orb_uses", "mk", "rec", "recOn", "casesOn"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
