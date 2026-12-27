import SFT.Orientation.GlueConditionsRead
import SFT.Orientation.GlueFormsRead
import SFT.Orientation.StabVary

/-!
# The conditions at points of the glued stabilization

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), Theorem 3.13 and Appendix 5.11.

At a glued surface the stabilization has the conditions `∑ f_j` of the values at the images of points `y_j` of the building. The glued section of two sections over the floors has there the values of the derivative `Ẇ` of the glued maps in a direction `q` of the chart at the building. So its conditions are those of the pair of sections and a small term `ϖ`, which comes from the change of the point of the chart.

* `CentreSetup.cvG_tan`, `CentreSetup.sev_of_value`: the values of a section on the glued surface, from those in the coordinates of the chart centred at the glued building.
* `CentreSetup.condDiff`: the term `ϖ`; it is the one of `tendsto_condDiff`.
* **`CentreSetup.cond_points`**: the condition `hπK` of `IsGluing.map_stack_near_addK`. The values of the glued section are a hypothesis.
* `glStab_fst`: the stabilization `glStab` satisfies the hypothesis on the conditions.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler SecCoord RetractBundle SFT.Orientation Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {y₀ : a.S.A.Obj} {hy₀ : y₀ ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy₀)
  {X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (X'.glued p₀' hp')} (C : Perturbation.Change S.T.i.X X' hp' Φ₀)

namespace CentreSetup

set_option maxHeartbeats 1600000 in
/-- `id × DΘ` on the tangent vectors of the first embedding. -/
theorem cvG_tan {y : S.T.i.X.Srf.S} (hy : y ∉ (endSystem δ S.T.i.X.hB).pts) (s : ℝ) (w : E) : S.cvG C y (s, tanMap E (emC S.T.i.X.L) (S.T.i.X.B.u y) w) = cvT X'.N (s, tanMap E (emC X'.L) (S.T.i.X.B.u y) w) := by
  have hyp : y ∉ S.T.i.X.B.punct := fun h => hy ((mem_pts_iff S.T.i.X.hB).2 (Or.inl h))
  have e1 : (mapOf δ S.T.i.X.𝓕.𝔅 S.T.i.X.L S.T.i.X.hB S.T.i.X.v₀ y).2 = S.T.i.X.L.emb (S.T.i.X.B.u y) := congrArg Prod.snd (S.T.i.X.h₀.1 _ hyp)
  rw [S.cvG_apply]
  refine Prod.ext rfl ?_
  change fderiv ℝ C.Θ (mapOf δ S.T.i.X.𝓕.𝔅 S.T.i.X.L S.T.i.X.hB S.T.i.X.v₀ y).2 ((crdN S.T.i.X.N).symm (tanMap E (emC S.T.i.X.L) (S.T.i.X.B.u y) w)) = _
  rw [e1]
  exact fderiv_tanMap C.smooth_Θ C.Θ_emb (S.T.i.X.B.u y) w

variable {S₁ : MapOn X'} {e : (MultiDisks.glued X'.𝓕.𝔅.𝒟 S₁.1.1.1 S₁.1.2).Iso S.T.i.X.Srf} {r : ℝ} (he : S₁.IsoTo S.T.i.X e r)
  {𝒜' : Ambient J (emC X'.L)} {h' : S₁.2.1.IsSmoothCylMap J.Jtilde S₁.2.2.1 S₁.2.2.2} {g : (MultiDisks.glued X'.𝓕.𝔅.𝒟 S₁.1.1.1 S₁.1.2).S → ℝ × (Fin X'.N → ℝ) →L[ℝ] ℝ × (Fin S.T.i.X.N → ℝ)}
  (hg : ∀ z ∉ S₁.2.1.pts, ∀ s v, g z (s, tanMap E (emC X'.L) (S₁.2.2.2 z) v) = (s, tanMap E (emC S.T.i.X.L) (S₁.2.2.2 z) v))
  {𝔞 : (sec (isMatched_mapBundle 𝒜' h') (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0 ≃L[ℝ] (sec (isMatched_mapBundle S.𝒜 S.h) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0}
  (h𝔞 : ∀ v z, sev (isMatched_mapBundle S.𝒜 S.h) ((le_refl 2).trans (Nat.le_succ 2)) 0 (e.φ z) (𝔞 v) = g z (sev (isMatched_mapBundle 𝒜' h') ((le_refl 2).trans (Nat.le_succ 2)) 0 z v))
  {D₁ : PunctChoice (endSystem δ S.T.i.X.hB) J S.T.i.X.B.a S.T.i.X.B.u}

set_option maxHeartbeats 1600000 in
include he hg h𝔞 in
/-- **The values of a section on the glued surface**: if the value of `𝔞 v` at the image of `ζ` is `V` in the coordinates of `y`, then the value of `v` at `ζ` is `V`. -/
theorem sev_of_value {ζ : (MultiDisks.glued X'.𝓕.𝔅.𝒟 S₁.1.1.1 S₁.1.2).S} (hζ : ζ ∉ S₁.2.1.pts) {v V}
    (hV : S.cvG C (e.φ ζ) (fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (D₁.fields S.𝒜 S.h) (le_refl 2) (e.φ ζ) (0, 𝔞 v)) = cvT X'.N V) :
    sev (isMatched_mapBundle 𝒜' h') ((le_refl 2).trans (Nat.le_succ 2)) 0 ζ v = V := by
  obtain ⟨s, w, h3⟩ := 𝒜'.exists_tv_of (sev_proj (isMatched_mapBundle 𝒜' h') v ζ)
  have hu : S₁.2.2.2 ζ = S.T.i.X.B.u (e.φ ζ) := he.u_eq _ hζ
  have h4 : fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (D₁.fields S.𝒜 S.h) (le_refl 2) (e.φ ζ) (0, 𝔞 v) = (s, tanMap E (emC S.T.i.X.L) (S₁.2.2.2 ζ) w) := by
    rw [fullEv_apply, map_zero, Pi.zero_apply, add_zero, h𝔞]
    exact (congrArg (g ζ) h3).trans (hg _ hζ s w)
  rw [h4, hu, S.cvG_tan C (fun h => hζ ((he.compat.pts _).2 h))] at hV
  refine h3.trans (Eq.trans ?_ ((cvT X'.N).injective hV))
  exact congrArg (fun q => (s, tanMap E (emC X'.L) q w)) hu

/-! ## 2. The conditions at points -/

section Points

variable {𝒜₁ : Ambient J (emC X'.L)} {h₁ : (endSystem δ X'.hB).IsSmoothCylMap J.Jtilde X'.B.a X'.B.u} {C₁ : SecCoord X' 𝒜₁ h₁} {Fc : FibreChange C₁} {D : X'.CRData} {𝒱₀ : Set (X'.Sp 0)} {𝒰 : Set ((KSrc X' 𝒜₁ h₁) 0)}
  (Fch : FaceChart C₁ Fc D 𝒱₀ 𝒰) {v : (KSrc X' 𝒜₁ h₁) 1} (hpar : Fch.par ((KSrc X' 𝒜₁ h₁).toBase 1 v) = p₀')
  {π : X'.Srf.S → (MultiDisks.glued X'.𝓕.𝔅.𝒟 S₁.1.1.1 S₁.1.2).S} (hπ : ∀ z, e.φ (π z) = S.glPoint C z)
  {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {p : (endSystem δ S.T.i.X.hB).Γ → Prop} [DecidablePred p]
  {𝔞' : (sec (isMatched_mapBundle 𝒜' h') (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0 ≃L[ℝ] ((sec (isMatched_mapBundle S.𝒜 S.h) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0) × ({x // p x} → ℝ × ℝ)} (h𝔞' : ∀ v, 𝔞' v = (𝔞 v, 0))
  {Z Z' : Set S.T.i.X.Srf.S} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V'] [CompleteSpace V'] {𝒱 : DomainVar S.T.i.X.Srf.j Z V} {𝒱' : DomainVar S.T.i.X.Srf.j Z' V'}
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
  {N₁ N₂ N' : Type*} [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [NormedAddCommGroup N'] [NormedSpace ℝ N']
  {e₁ : (V × Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2)) →L[ℝ] N₁} {e₂ : (V' × Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2)) →L[ℝ] N₂}
  {c : ConstraintCut e₁ X₁} {c' : ConstraintCut e₂ X₂} {e' : _ →L[ℝ] N'} {c'' : ConstraintCut e' X₂} (hc'' : ∀ x, c''.incl x = endSort S.𝒜 S.h (le_refl 2) 0 p V' (c'.incl x))
  {Θ : X₂ ≃L[ℝ] X₁} {Kc : V' →L[ℝ] Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2)} (hΘ : ∀ x, c.incl (Θ x) = (DomainVar.proj 𝒱 𝒱' (c'.incl x).1, (c'.incl x).2 + Kc (c'.incl x).1))

set_option maxHeartbeats 1600000 in
include hc'' hΘ h𝔞' in
/-- The element of the glued surface without variations and with the constants `0` at the free ends. -/
theorem incl_eq_section {x : X₁} (hx : (c''.incl (Θ.symm x)).1 = 0) {z} (hz : 𝔞' z = (c''.incl (Θ.symm x)).2) : (c.incl x).2 = (0, 𝔞 z) := by
  have h1 : c'.incl (Θ.symm x) = (0, (0, 𝔞 z)) := by
    refine (endSort S.𝒜 S.h (le_refl 2) 0 p V').injective ?_
    rw [← hc'']
    refine Prod.ext (hx.trans rfl) ?_
    rw [← hz, h𝔞']; rfl
  have h2 : (c.incl x).2 = (c'.incl (Θ.symm x)).2 + Kc (c'.incl (Θ.symm x)).1 := (congrArg (fun q => (c.incl q).2) (Θ.apply_symm_apply x).symm).trans (congrArg Prod.snd (hΘ (Θ.symm x)))
  refine h2.trans ((congrArg (fun q => q.2 + Kc q.1) h1).trans ?_)
  exact (congrArg ((0, 𝔞 z) + ·) (map_zero Kc)).trans (add_zero _)

/-- **The change of the conditions at points** at the point `v` of the chart: `∑ f_j (V_u(y_j) Dr - V_c(y_j)) j₀`, `u = r(c + v)`. -/
def condDiff {G W ι : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι] (y : ι → X'.Srf.S) (f : ι → ℝ × (Fin X'.N → ℝ) →L[ℝ] W) (j₀ : G →L[ℝ] (KSrc X' 𝒜₁ h₁) 0) (v : (KSrc X' 𝒜₁ h₁) 1) : G →L[ℝ] W :=
  ∑ j, f j ∘L (dTot C₁ (Fch.r (kcen X' 𝒜₁ h₁ + (KSrc X' 𝒜₁ h₁).toBase 1 v)) (y j) ∘L retL Fch v - dTot C₁ (kcen X' 𝒜₁ h₁) (y j)) ∘L j₀

set_option maxHeartbeats 1600000 in
include he hg h𝔞 hpar hπ h𝔞' hc'' hΘ in
/-- **The conditions at points**: the condition `hπK` of `IsGluing.map_stack_near_addK`. `x ↦ ξ x` are the glued elements (`(sliceGlue d s A a (𝔰.y x)).1`), `j₀ x` their directions in the chart at the building, `m x` the pairs of sections over the two floors.

* `hval`: the values of `ξ x` on the glued surface are those of the derivative `Ẇ` of the glued maps in the direction `j₀ x`.
* `hcen`: at the point of the chart the field `Ẇ` is the derivative of `E_n + h` (`exists_faceChart_centre`).
* `h𝒮₀`, `h𝒮`: the conditions of the two stabilizations are `∑ f_j` of the values at `y_j` (`glStab_π`, `dTot_of_common`). -/
theorem cond_points {G W ι : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι] {y : ι → X'.Srf.S} {f : ι → ℝ × (Fin X'.N → ℝ) →L[ℝ] W} {j₀ : G →L[ℝ] (KSrc X' 𝒜₁ h₁) 0}
    (hyp : ∀ j, y j ∉ (endSystem δ X'.hB).pts) (hyd : ∀ j, y j ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p₀'.1)) (hyl : ∀ j, IsLow X' p₀' (y j)) (hyS : ∀ j, π (y j) ∉ S₁.2.1.pts)
    (hE : ∀ x, IsEq (j₀ x)) {ξ : G → X₁} (hx : ∀ x, (c''.incl (Θ.symm (ξ x))).1 = 0)
    (hval : ∀ x, ∀ z ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p₀'.1), z ∉ (endSystem δ X'.hB).pts → ∀ y', C.glIso.φ y' = Perturbation.Change.toGl X' p₀' z →
      S.cvG C y' (fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (D₁.fields S.𝒜 S.h) (le_refl 2) y' (c.incl (ξ x)).2) = cvT X'.N (gVel X' p₀' (velL Fch v (j₀ x)) (ChartData.pr p₀' z)))
    (hcen : ∀ {z}, z ∉ (endSystem δ X'.hB).pts → IsLow X' (Fch.par ((KSrc X' 𝒜₁ h₁).toBase 1 v)) z → ∀ {w}, IsEq w →
      gVel X' (Fch.par ((KSrc X' 𝒜₁ h₁).toBase 1 v)) (velL Fch v w) (ChartData.pr (Fch.par ((KSrc X' 𝒜₁ h₁).toBase 1 v)) z) = dTot C₁ (Fch.r (kcen X' 𝒜₁ h₁ + (KSrc X' 𝒜₁ h₁).toBase 1 v)) z (retL Fch v w))
    {E₁ F₁ H₁ A₀ N₀ N₀' : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [NormedAddCommGroup N₀] [NormedSpace ℝ N₀] [NormedAddCommGroup N₀'] [NormedSpace ℝ N₀']
    {𝒮₀ : Stab ((sec (isMatched_mapBundle 𝒜' h') (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0) H₁ A₀ (W × N₀)} (h𝒮₀ : ∀ η, (𝒮₀.π η).1 = ∑ j, f j (sev (isMatched_mapBundle 𝒜' h') ((le_refl 2).trans (Nat.le_succ 2)) 0 (π (y j)) η))
    {𝒮 : Stab E₁ F₁ A₀ (W × N₀')} {m : G → E₁} (h𝒮 : ∀ x, (𝒮.π (m x)).1 = ∑ j, f j (dTot C₁ (kcen X' 𝒜₁ h₁) (y j) (j₀ x))) (x : G) (z) (hz : 𝔞' z = (c''.incl (Θ.symm (ξ x))).2) :
    (𝒮₀.π z).1 = (𝒮.π (m x)).1 + condDiff Fch y f j₀ v x := by
  have h1 := S.incl_eq_section h𝔞' hc'' hΘ (hx x) hz
  rw [h𝒮₀, h𝒮, condDiff, sum_cond_add_condDiff]
  refine Finset.sum_congr rfl fun j _ => congrArg (f j) ?_
  have h2 := hval x (y j) (hyd j) (hyp j) (S.glPoint C (y j)) (S.glIso_glPoint C (y j))
  rw [h1, ← hπ] at h2
  refine (S.sev_of_value C he hg h𝔞 (hyS j) h2).trans ?_
  subst hpar
  exact hcen (hyp j) (hyl j) (hE x)

end Points

end CentreSetup

end SFT

/-! ## 3. The stabilization `glStab` -/

namespace SFT.Orientation

open EndSystem EndBundle BuildingDisks NodedSurface ChartData SFT.Filler SecCoord Building SFT.Glue NeckSurf
open GWMemoir.Neck (IsCutoff)
open SFT.Fredholm (SumV sumCS)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX
attribute [-instance] fintypePr

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}
  {T : ∀ j, PairFrameAt 𝒜 h j} {M : ℕ} {e : Fin M ≃ Pr X.B} {J' : ∀ _ : Fin M, ComplexStr (SumV (GWMemoir.StdE (n - 1)))} {δ' : Fin M → ℝ}
  {hBn : (mapBundle 𝒜 h.free).IsMatched} {S : ∀ _ : Fin M, SFT.Fredholm.SmLoop (SumV (GWMemoir.StdE (n - 1)))} [∀ i, FiniteDimensional ℝ (SFT.Fredholm.kerLoops (J' i) (S i).1)]
  {H' : FramePairs (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T true) (nbF e T false) 0 J' (fun i => (S i).1) δ'} {hA : (mapBundle 𝒜 h.free).IsZeroOrder (mapTerm 𝒜 X.B.a X.B.u)}
  {hE : ∀ x ∈ (endSystem δ X.hB).free.pts, ∃ U, x ∈ U ∧ HasFrame (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) U}
  {eδ : ∀ b i, (endSystem δ X.hB).free.w 0 (nbF e T b i).x = δ' i} {ρ θ : ℝ → ℝ} {hM : NeckMatrix ρ θ} {lam : ∀ i, Mdl.Sp (SumV (GWMemoir.StdE (n - 1))) (2 + 0 + 1) (H'.pos i).le →L[ℝ] SFT.Fredholm.kerLoops (J' i) (S i).1}
  {c₀ : NeckSurf.Csts J' S →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0} {K : Type} (𝒟 : Glued H' hA hE hBn le_rfl eδ hM lam c₀ K)
  {A₀ W N₀ : Type} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup N₀] [NormedSpace ℝ N₀] [FiniteDimensional ℝ N₀] {ι : Type} [Fintype ι]

/-- **The first conditions of `glStab`** are the sums of the values at the points `π (y_j)`, if the comparison with the surface of the centre is `π` (`GluedMaps.IsGlued`). -/
theorem glStab_fst (c : A₀ →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0) (y : ι → X.Srf.S) (t : K) (g : ι → ℝ × (Fin X.N → ℝ) →L[ℝ] W × N₀) {π : X.Srf.S → _} (hπ : ∀ z, (𝒟.a t).τ.symm z = π z) (η) :
    ((glStab 𝒟 c y t g).π η).1 = ∑ j, (ContinuousLinearMap.fst ℝ W N₀ ∘L g j) (sev (𝒟.hB' t) (le_rfl.trans (Nat.le_succ 2)) 0 (π (y j)) η) := by
  rw [glStab_π, Prod.fst_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [hπ]; rfl

end SFT.Orientation

