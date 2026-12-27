import SFT.Perturbation.PieceLimitsFloors
import SFT.Perturbation.PieceLimitsChange
import SFT.Building.TransitionAngles

/-!
# The parameters of the maps on a building without its trivial floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4, 8 and 12.1; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 4 and 7.

`B` is a building, `W` a range of its floors, `C` the building of the kept floors of `W`, with the inclusion `ε`, the discs and the loops of `B`, and `v₀`, `v₀' = res_κ(v₀)` are the centres of the spaces of maps.

* `RemovalData`: these data.
* **`RemovalData.exists_par`**: there is a continuous change `π` of the constants and phases, with `π(v₀) = v₀'`, such that for all parameters `x` of `B` near the centre the gluing constant of `C` with the parameters `r'`, `π(x)` is the constant of the chain of `B`.
* **`RemovalData.exists_dropGluing`**: so the glued surfaces can be compared by `DropGluing`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SmallDiskStructure
open Polyfold Polyfold.CylinderSobolev SFT.Orbit
open GWMemoir.Neck

noncomputable section

namespace SFT

open NodedSurface BuildingDisks BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ}
  {I' : Type} [Finite I'] {Y' : I' → NodalSurface 0} {C : BuildingData H (NodedSurface.sigma Y')} {hC : C.IsBuilding 3 (δ.δ 0).δ}
  {W : Set (NodedSurface.sigma Y).S} {l h : ℕ} {ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S}
  {𝔅 : BuildingDisks B} {L : BaseLoops B N} {𝔅' : BuildingDisks C} {L' : BaseLoops C N} {κ : IfacePair C → ℤ} {v₀ : (ZSp δ hB N) 0}
  {Λ : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → ℂ}

/-- **The data on a building `B` and on the building `C` of the kept floors of a range `W`**: the discs and the loops of `C` are those of `B`, `v₀` and its restriction are centres, and the cylinders which are removed are orbit cylinders with linear discs. -/
structure RemovalData (hB : B.IsBuilding 3 (δ.δ 0).δ) (hC : C.IsBuilding 3 (δ.δ 0).δ) (W : Set (NodedSurface.sigma Y).S) (l h : ℕ) (ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S) (𝔅 : BuildingDisks B) (L : BaseLoops B N) (𝔅' : BuildingDisks C) (L' : BaseLoops C N)
    (κ : IfacePair C → ℤ) (v₀ : (ZSp δ hB N) 0) (Λ : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → ℂ) : Prop where
  isRange : B.IsRange W l h
  drop : IsDrop B W h C ε
  disc : DiscRestr 𝔅' 𝔅 ε
  loop : LoopRestr L' L ε
  orb : ∀ z z', B.orbit z = B.orbit z' → (B.orbit z).isSome → L.γ z = L.γ z'
  center : IsCenter 𝔅 L v₀
  center' : IsCenter 𝔅' L' ((drop.isRestr isRange hB hC).resZ hC hB κ v₀)
  κ_zero : ∀ z : IfacePair C, B.IsIface (ε z.1.1) (ε z.1.2) → κ z = 0
  cyl : OrbitCylDiscs B W 𝔅 Λ

namespace RemovalData

variable (X : RemovalData hB hC W l h ε 𝔅 L 𝔅' L' κ v₀ Λ)
include X

theorem isRestr : C.IsRestr B ε := X.drop.isRestr X.isRange hB hC

theorem mem_W (y : (NodedSurface.sigma Y').S) : ε y ∈ W ∧ B.Kept W (B.floor (ε y)) := by
  have h1 := X.drop.range.subset ⟨y, rfl⟩
  exact ⟨h1.1, h1.2.2⟩

/-- **The change of the constants and phases.** The angle at the pair `z` is the angle of the chain; the constant at its upper end is changed by a number `D` which is `0` at the centre. -/
theorem exists_par : ∃ π : NPar B → NPar C, Continuous π ∧ π (ZSp.par v₀) = X.isRestr.resPar κ (ZSp.par v₀) ∧
    (∀ z : IfacePair C, B.IsIface (ε z.1.1) (ε z.1.2) → ∀ m, (π m).1 z = (X.isRestr.resPar κ m).1 z) ∧
    ∀ x ∈ glueDom (N := N) hB, ∀ z : IfacePair C, (∀ m : Fin B.top, B.floor (ε z.1.1) ≤ m → (m : ℕ) < B.floor (ε z.1.2) → x.1 m ≠ 0) →
      ∀ ρ : ℝ, 0 < ρ → expProfile ρ = profSum x.1 (B.floor (ε z.1.1)) (B.floor (ε z.1.2)) → (ρ, ((π (ZSp.par x.2.2)).1 z).2.1 - ((π (ZSp.par x.2.2)).1 z).1) ∈ rhoDomain (perOf C z.1.1) →
        ChainConst B W (gluePar x) Λ (ε z.1.1) (ε z.1.2) (gluingConst (parGl (perOf C z.1.1) (ρ, (π (ZSp.par x.2.2)).1 z))) := by
  have hR := X.isRestr
  let _ := hB.fintypeFree
  let _ := hC.fintypeFree
  have key : ∀ z : IfacePair C, ∃ R, Chain B W (ε z.1.1) (ε z.1.2) R := fun z => (X.drop.iface _ _).1 z.2
  choose R hch using key
  choose D θ c1 c2 h1 h2 h3 h4 using fun z => (hch z).exists_par X.center X.orb X.cyl
  -- the angles at the centre
  have hN : ∀ z : IfacePair C, ∃ j : ℤ, θ z (ZSp.par v₀) = ((X.isRestr.resPar κ (ZSp.par v₀)).1 z).2.2.2 + j := fun z => by
    have hz1 : z.1.1 ∈ C.punct ∪ (NodedSurface.sigma Y').nodalPts := Or.inr z.2.mem_nodalPts.1
    have hz2 : z.1.2 ∈ C.punct ∪ (NodedSurface.sigma Y').nodalPts := Or.inr z.2.mem_nodalPts.2
    obtain ⟨u, hu⟩ := (𝔅'.isHolChart hz1).1.dφ_surjective (Complex.exp (-2 * Real.pi * ((X.isRestr.resPar κ (ZSp.par v₀)).1 z).2.2.2 * Complex.I))
    obtain ⟨w, hw⟩ := (𝔅'.isHolChart hz2).1.dφ_surjective 1
    have a1 : (u, w) ∈ angleOf δ 𝔅' hC (hR.resZ hC hB κ v₀) z.1.1 z.1.2 := (mem_angleOf _).2 ⟨z.2, 1, one_pos, by
      rw [hu, hw, mul_one, BuildingData.IsRestr.resZ, ZSp.par_mk, Complex.ofReal_one, one_mul]⟩
    rw [X.center'.2, X.drop.angle _ _ _ (hch z), h2 z] at a1
    obtain ⟨r, hr, a2⟩ := a1
    simp only [Prod.map] at a2
    rw [← hR.dφ_chart X.disc hC hz1, ← hR.dφ_chart X.disc hC hz2, hu, hw, mul_one, exp_theta] at a2
    exact exists_int_of_dir hr one_pos (by rw [Complex.ofReal_one, one_mul]; exact a2.symm)
  choose j hj using hN
  let π : NPar B → NPar C := fun m => (fun z => (((hR.resPar κ m).1 z).1, ((hR.resPar κ m).1 z).2.1 + D z m, ((hR.resPar κ m).1 z).2.2.1, θ z m - j z), (hR.resPar κ m).2)
  have hcont : Continuous (hR.resPar κ) := (hR.contDiff_resPar κ).continuous
  refine ⟨π, ?_, ?_, fun z hz m => ?_, fun x hx z h0 ρ hρ hρ' hd => ?_⟩
  · have b1 : ∀ z, Continuous fun m => (hR.resPar κ m).1 z := fun z => (continuous_apply z).comp (continuous_fst.comp hcont)
    refine Continuous.prodMk (continuous_pi fun z => ?_) (continuous_snd.comp hcont)
    exact (continuous_fst.comp (b1 z)).prodMk (((continuous_fst.comp (continuous_snd.comp (b1 z))).add (c1 z)).prodMk
      ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (b1 z)))).prodMk ((c2 z).sub continuous_const)))
  · refine Prod.ext (funext fun z => ?_) rfl
    simp only [π, h1 z, add_zero, hj z, add_sub_cancel_right]
  · obtain ⟨a1, a2⟩ := h3 z hz
    have a3 := hR.angle_resPar hB κ m z hz (X.κ_zero z hz)
    have a4 := hR.angle_resPar hB κ (ZSp.par v₀) z hz (X.κ_zero z hz)
    have a5 := hj z
    rw [a2, a4] at a5
    have a6 : (j z : ℝ) = 0 := by linarith
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
    · simp only [π, a1, Pi.zero_apply, add_zero]
    · simp only [π, a6, sub_zero, a2, a3]
  · have a1 := h4 z (hR.pEnd (.inl z)) (hR.pEnd (.inr (.inl z))) (hR.pt_pEnd _) (hR.pt_pEnd _) x hx h0
    have hT : perOf C z.1.1 = perOf B (ε z.1.1) := (perOf_congr (hR.orbit _)).1
    have hT0 : 0 < perOf C z.1.1 := perOf_pos _
    have e : gluingConst (parGl (perOf C z.1.1) (ρ, (π (ZSp.par x.2.2)).1 z)) = expPolar ((expProfile ρ + (((π (ZSp.par x.2.2)).1 z).2.1 - ((π (ZSp.par x.2.2)).1 z).1)) / perOf C z.1.1, ((π (ZSp.par x.2.2)).1 z).2.2.2) :=
      gluingConst_orbitGluing hT0 hρ hd _
    have e2 : ∀ s t : ℝ, expPolar (s, t - (j z : ℝ)) = expPolar (s, t) := fun s t => by
      have := GWMemoir.expPolar_add_int s t (-(j z))
      rwa [Int.cast_neg, ← sub_eq_add_neg] at this
    rw [e]
    simp only [π]
    rw [e2, hρ', hT]
    exact a1

/-! ## The glued surfaces -/

/-- A nodal pair inside the floors of `C`, as a pair of `B`. -/
def resNode (p : FloorNode C) : FloorNode B := ⟨p.1.map ε, by
  obtain ⟨p, h1, h2⟩ := p
  induction p using Sym2.ind with
  | _ y y' =>
    have hy := h2 y (Sym2.mem_mk_left _ _)
    refine ⟨((X.drop.node y y').1 ⟨h1, (notMem_punct_of_node hC h1 hy).2⟩).1, fun z hz => ?_⟩
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact fun h => hy ((X.isRestr.punct y).1 h)
    · exact fun h => h2 y' (Sym2.mem_mk_right _ _) ((X.isRestr.punct y').1 h)⟩

/-- **The parameters `x'` of `C` belong to the parameters `x` of `B`**: `r'` is the parameter of the interfaces between two kept floors, the parameters at the nodal pairs are the same, and the constants and phases are changed by `π`. -/
structure Rel (f : ℕ → ℕ) (π : NPar B → NPar C) (x : (GSp δ hB N) 0) (x' : (GSp δ hC N) 0) : Prop where
  r : ∀ i : Fin C.top, x'.1 i = chainPar x.1 (f i) (f (i + 1))
  a : ∀ p, x'.2.1 p = x.2.1 (X.resNode p)
  par : ZSp.par x'.2.2 = π (ZSp.par x.2.2)

/-- Properties of the change `π` of `exists_par`. -/
structure IsParChange (π : NPar B → NPar C) : Prop where
  cont : Continuous π
  center : π (ZSp.par v₀) = X.isRestr.resPar κ (ZSp.par v₀)
  iface : ∀ z : IfacePair C, B.IsIface (ε z.1.1) (ε z.1.2) → ∀ m, (π m).1 z = (X.isRestr.resPar κ m).1 z
  chain : ∀ x ∈ glueDom (N := N) hB, ∀ z : IfacePair C, (∀ m : Fin B.top, B.floor (ε z.1.1) ≤ m → (m : ℕ) < B.floor (ε z.1.2) → x.1 m ≠ 0) →
      ∀ ρ : ℝ, 0 < ρ → expProfile ρ = profSum x.1 (B.floor (ε z.1.1)) (B.floor (ε z.1.2)) → (ρ, ((π (ZSp.par x.2.2)).1 z).2.1 - ((π (ZSp.par x.2.2)).1 z).1) ∈ rhoDomain (perOf C z.1.1) →
        ChainConst B W (gluePar x) Λ (ε z.1.1) (ε z.1.2) (gluingConst (parGl (perOf C z.1.1) (ρ, (π (ZSp.par x.2.2)).1 z)))

theorem exists_isParChange : ∃ π, X.IsParChange π := by
  obtain ⟨π, h1, h2, h3, h4⟩ := X.exists_par
  exact ⟨π, h1, h2, h3, h4⟩

variable {X} {f : ℕ → ℕ} (F : KeptFloors (B.Kept W) l h C.top f) (hf : ∀ y, B.floor (ε y) = f (C.floor y)) {π : NPar B → NPar C} (hπ : X.IsParChange π)

include F hf hπ

/-- **The glued surfaces can be compared.** -/
theorem dropGluing {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) (hh : h ≤ B.top) (G : GluedNextTo (B.Kept W) l h x.1) {x' : (GSp δ hC N) 0} (hx' : x' ∈ glueDom hC) (R : X.Rel f π x x')
    {k : ∀ c, AlmostComplexStructure E2 (Y c).S} {k' : ∀ c, AlmostComplexStructure E2 (Y' c).S} (emb : NodedSurface.IsEmb (X := MultiDisks.withK k) (Y := MultiDisks.withK k') ε)
    (cyl : ∀ q p, q ∈ W → B.IsDropped W (B.floor q) → B.IsCylPair q p → ∃ (φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ) (d₁ d₂ : ℂ), (MultiDisks.withK k).IsCylCoord q p φ φ' ∧ d₁ ≠ 0 ∧ d₂ ≠ 0 ∧ d₁ * d₂ = Λ q p ∧
      (∀ w : ℂ, ‖w‖ < 1 → (𝔅.chart q).symm w = φ.symm (w / d₁)) ∧ ∀ w : ℂ, ‖w‖ < 1 → (𝔅.chart p).symm w = φ'.symm (w / d₂)) :
    DropGluing B W l h 𝔅 (gluePar x) k C 𝔅' (gluePar x') k' ε Λ := by
  have hW := X.isRange
  have hr0 := hx.2
  have hr1 := hx.1.2.1
  have hzero : ∀ (z : IfacePair B), (gluePar x).at' z.1.1 = 0 ↔ x.1 (ifaceIdx hB z) = 0 := fun z => by
    rw [gluePar_at_nodes hx z.2.1, gluingConst_eq_zero_iff]; exact glPar_iface_eq_zero_iff hx z
  have hzero' : ∀ (z : IfacePair B), (gluePar x).at' z.1.2 = 0 ↔ x.1 (ifaceIdx hB z) = 0 := fun z => by
    rw [← (gluePar x).at_eq_of_mem_nodes z.2.1]; exact hzero z
  refine ⟨hW, X.drop, emb, fun z hz w hw => X.disc z (Or.inr hz) w (mem_closedBall_zero_iff.2 hw.le), cyl, fun z z' hz h1 h2 => ?_, fun z z' hz h1 h2 h3 => ?_, fun y y' hy => ?_, fun y y' hy c hc => ?_⟩
  · -- the pairs cut by `W`
    rcases hB.floor_node z z' hz with a1 | a1 | a1
    · exact absurd (hW.node z z' ⟨hz, a1⟩ h1) h2
    · refine (hzero ⟨(z, z'), a1⟩).2 (G.cut _ (Or.inr ?_))
      exact hW.pos z h1 (Or.inr ⟨_, a1⟩) fun w hw hw' => h2 (a1.eq_right hw ▸ hw')
    · refine (hzero' ⟨(z', z), a1⟩).2 (G.cut _ (Or.inl ?_))
      have := hW.neg z h1 (Or.inr ⟨_, a1⟩) fun w hw hw' => h2 (a1.eq_left hw ▸ hw')
      exact a1.2.symm.trans this
  · -- the pairs next to the removed floors
    rcases hB.floor_node z z' hz with a1 | a1 | a1
    · exfalso
      obtain ⟨i, hi⟩ := DropGluing.exists_rcyl hB hW.clopen h1 h3
      have hn := BuildingData.IsShape.notMem_punct_of_isNode hB.isShape (⟨hz, a1⟩ : B.IsNode z z')
      rcases DropGluing.rcyl_special hB i hi (Or.inr ⟨_, hz, Sym2.mem_mk_left _ _⟩) with rfl | rfl
      · exact hn (Or.inr i.2.1.1)
      · exact hn (Or.inl i.2.1.2.1)
    · have h4 := hW.floor_ge z h1
      have h5 := hW.floor_le z' h2
      have h6 := a1.2
      exact fun e => G.glued (ifaceIdx hB ⟨(z, z'), a1⟩) h4 (by change B.floor z < h; omega) (Or.inl h3) ((hzero ⟨(z, z'), a1⟩).1 e)
    · have h4 := hW.floor_ge z' h2
      have h5 := hW.floor_le z h1
      have h6 := a1.2
      exact fun e => G.glued (ifaceIdx hB ⟨(z', z), a1⟩) h4 (by change B.floor z' < h; omega) (Or.inr (by change ¬ B.Kept W (B.floor z' + 1); rw [← h6]; exact h3)) ((hzero' ⟨(z', z), a1⟩).1 e)
  · -- the nodal pairs inside the floors
    have hn := (X.drop.node y y').1 hy
    have hp : ∀ z ∈ s(y, y'), z ∉ C.punct := fun z hz => by
      have h1 := BuildingData.IsShape.notMem_punct_of_isNode hC.isShape hy
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      · exact h1
      · exact (notMem_punct_of_node hC hy.1 h1).1
    rw [gluePar_at_nodes hx' hy.1, gluePar_at_nodes hx hn.1]
    exact congrArg gluingConst ((glPar_node x' ⟨s(y, y'), hy.1, hp⟩).trans ((R.a _).trans (glPar_node x (X.resNode ⟨s(y, y'), hy.1, hp⟩)).symm))
  · -- the interface pairs
    let z : IfacePair C := ⟨(y, y'), hy⟩
    have hl := hC.floor_le y'
    have e0 := hy.2
    have hyt : C.floor y < C.top := by omega
    have f1 : B.floor (ε y) = f (C.floor y) := hf y
    have f2 : B.floor (ε y') = f (C.floor y + 1) := by rw [hf y', e0]
    have e1 : x'.1 (ifaceIdx hC z) = chainPar x.1 (f (C.floor y)) (f (C.floor y + 1)) := R.r _
    have e2 : (gluePar x').at' y = gluingConst (parGl (perOf C y) (chainPar x.1 (f (C.floor y)) (f (C.floor y + 1)), (π (ZSp.par x.2.2)).1 z)) := by
      rw [gluePar_at_nodes hx' hy.1]
      refine congrArg gluingConst ((glPar_iface x' z).trans ?_)
      rw [e1, ← R.par]; rfl
    by_cases h0 : chainPar x.1 (f (C.floor y)) (f (C.floor y + 1)) = 0
    · rcases F.step G hh hyt with h1 | ⟨h1, h2, h3⟩
      · exact absurd h0 ((KeptFloors.chainPar_ne_iff hr0 hr1).2 h1)
      · obtain ⟨S, hS⟩ := (X.drop.iface y y').1 hy
        have hi : B.IsIface (ε y) (ε y') := by
          cases hS with
          | base _ _ h _ => exact h
          | step hc hk hp h _ =>
            have b1 := (hc.floors hB).1
            have b2 := hp.floor_eq hB
            have b3 := h.2
            omega
        have b1 := X.mem_W y
        have b2 := X.mem_W y'
        have b3 := ChainConst.unique hB hc (.base b1.1 b1.2 hi b2.1)
        rw [b3, (hzero ⟨(ε y, ε y'), hi⟩).2 (by rw [show ifaceIdx hB ⟨(ε y, ε y'), hi⟩ = ⟨f (C.floor y), h2⟩ from Fin.ext f1]; exact h3)]
        rw [gluePar_at_nodes hx' hy.1, gluingConst_eq_zero_iff]
        exact (glPar_iface_eq_zero_iff hx' z).2 (e1.trans h0)
    · have h1 := (KeptFloors.chainPar_ne_iff hr0 hr1).1 h0
      have h2 := lengthDomain_subset_rhoDomain (perOf_pos _) (lengthDomain_of_mem hx' z)
      have h3 := hπ.chain x hx z (by change ∀ m : Fin B.top, B.floor (ε y) ≤ m → (m : ℕ) < B.floor (ε y') → _; rw [f1, f2]; exact h1) _ ((chainPar_nonneg hr0 hr1 _ _).lt_of_ne (Ne.symm h0))
        (by change _ = profSum x.1 (B.floor (ε y)) (B.floor (ε y')); rw [f1, f2]; exact expProfile_chainPar hr0 hr1 h0) (by rw [e1, ifPar, R.par] at h2; exact h2)
      rw [e2]
      exact ChainConst.unique hB h3 hc

end RemovalData

end SFT
