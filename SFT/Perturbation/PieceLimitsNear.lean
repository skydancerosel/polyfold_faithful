import SFT.Perturbation.PieceLimitsAgree
import SFT.Building.PartTransitionNat

/-!
# The parameters of the pieces near the centre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4, 8 and 12.1; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 and Section 3.3; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 4, 7 and 8.

`B` is a building with the centre `v₀`, `W` a range of its floors, `C` the building of the kept floors of `W`.

* `eventually_at_small`: the necks are long near the centre.
* **`RemovalData.exists_match`**: for every depth `ℓ` there is a map `x ↦ x'` from the parameters of `B` near the centre, with `r ≥ 0`, to the parameters of `C`, which tends to the centre of `C`, such that `x`, `x'` correspond to each other off the depth `ℓ` whenever the interfaces between `W` and the other floors are not glued,
those next to the removed floors are glued, and the glued map of `x` has values in `ℝ × Q`. The glued map of `x'` has values in `ℝ × Q`.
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

/-- **The gluing constants are small near the centre.** -/
theorem eventually_at_small (v₀ : (ZSp δ hB N) 0) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x in 𝓝 (((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), v₀) : (GSp δ hB N) 0), x ∈ glueDom hB → ∀ z ∈ (NodedSurface.sigma Y).nodalPts, ‖(gluePar x).at' z‖ < c := by
  have := Fintype.ofFinite I
  have hfin := (NodedSurface.sigma Y).finite_nodalPts
  have h1 : ∀ z ∈ (NodedSurface.sigma Y).nodalPts, ∀ᶠ x in 𝓝 (((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), v₀) : (GSp δ hB N) 0), x ∈ glueDom hB → ‖(gluePar x).at' z‖ < c := fun z hz => by
    obtain ⟨p, hp, hzz⟩ := hz
    obtain ⟨z', rfl⟩ := Sym2.mem_iff_exists.1 hzz
    have h2 : Tendsto (fun x : (GSp δ hB N) 0 => glPar x s(z, z')) (𝓝 (((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), v₀) : (GSp δ hB N) 0)) (𝓝 0) := by
      refine tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒰 h𝒰 => ?_
      have h3 := (GlueTendsto.of_tendsto (𝒰 := 𝒰) (x := fun x : (GSp δ hB N) 0 => x) h𝒰).glPar (mem_glueDom_of_zero rfl rfl) s(z, z')
      rwa [BuildingFamily.glPar_zero] at h3
    have h3 := (continuous_gluingConst.tendsto 0).comp h2
    rw [(gluingConst_eq_zero_iff (a := 0)).2 rfl] at h3
    filter_upwards [h3.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < c by rwa [norm_zero]))] with x hx hxd
    rw [gluePar_at_nodes hxd hp]
    exact hx
  filter_upwards [(eventually_all_finite hfin).2 h1] with x hx hxd z hz using hx z hz hxd

omit [T2Space Q] in
/-- Small constants belong to long necks. -/
theorem long_of_small {a : ℂ} (h0 : a ≠ 0) {ℓ : ℝ} (h : ‖a‖ < Real.exp (-2 * Real.pi * (2 * ℓ + 2))) : ℓ ≤ radius a / 2 - 1 := by
  by_contra h1
  have h2 := (radius_le_iff h0 (2 * ℓ + 2)).1 (by linarith)
  exact absurd h (not_lt.2 h2)

namespace RemovalData

variable {I' : Type} [Finite I'] {Y' : I' → NodalSurface 0} {C : BuildingData H (NodedSurface.sigma Y')} {hC : C.IsBuilding 3 (δ.δ 0).δ}
  {W : Set (NodedSurface.sigma Y).S} {l h : ℕ} {ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S}
  {𝔅 : BuildingDisks B} {L : BaseLoops B N} {𝔅' : BuildingDisks C} {L' : BaseLoops C N} {κ : IfacePair C → ℤ} {v₀ : (ZSp δ hB N) 0}
  {Λ : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → ℂ}

/-- **The parameters `x'` of the building without the trivial floors.** -/
theorem exists_match (X : RemovalData hB hC W l h ε 𝔅 L 𝔅' L' κ v₀ Λ) {f : ℕ → ℕ} (F : KeptFloors (B.Kept W) l h C.top f) (hf : ∀ y, B.floor (ε y) = f (C.floor y)) (hh : h ≤ B.top)
    {β : ℝ → ℝ} (hβ : IsCutoff β) (R : TargetProj L) (R' : TargetProj L') (hRR : ∀ s, R'.toFun s = R.toFun s) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ∃ g : (GSp δ hB N) 0 → (GSp δ hC N) 0,
      Tendsto g (𝓝[{x | ∀ m, 0 ≤ x.1 m}] (((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), v₀) : (GSp δ hB N) 0)) (𝓝 (((0 : Fin C.top → ℝ), (0 : FloorNode C → ℂ), (X.drop.isRestr X.isRange hB hC).resZ hC hB κ v₀) : (GSp δ hC N) 0)) ∧
      ∀ᶠ x in 𝓝[{x | ∀ m, 0 ≤ x.1 m}] (((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), v₀) : (GSp δ hB N) 0), GluedNextTo (B.Kept W) l h x.1 → (∀ m, 0 ≤ (g x).1 m) ∧
        ∀ {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) {k' : ∀ c, AlmostComplexStructure E2 (Y' c).S} (hk' : ∀ c, (𝔅'.𝒟 c).AgreesOn (k' c))
          (_ : NodedSurface.IsEmb (X := MultiDisks.withK k) (Y := MultiDisks.withK k') ε)
          (_ : ∀ q p, q ∈ W → B.IsDropped W (B.floor q) → B.IsCylPair q p → ∃ (φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ) (d₁ d₂ : ℂ), (MultiDisks.withK k).IsCylCoord q p φ φ' ∧ d₁ ≠ 0 ∧ d₂ ≠ 0 ∧ d₁ * d₂ = Λ q p ∧
            (∀ w : ℂ, ‖w‖ < 1 → (𝔅.chart q).symm w = φ.symm (w / d₁)) ∧ ∀ w : ℂ, ‖w‖ < 1 → (𝔅.chart p).symm w = φ'.symm (w / d₂))
          (_ : ∀ q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x), q ∉ B.punct → (glueAt β 𝔅 L hk x q).2 ∈ range L.emb),
          X.Match f (β := β) hk hk' x (g x) ℓ ∧ ∀ y ∈ MultiDisks.dom 𝔅'.𝒟 (gluePar (g x)), y ∉ C.punct → (glueAt β 𝔅' L' hk' (g x) y).2 ∈ range L'.emb := by
  have := Fintype.ofFinite I
  have hR := X.isRestr
  set x₀ : (GSp δ hB N) 0 := ((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), v₀) with hx₀
  set v₀' := hR.resZ hC hB κ v₀ with hv₀'
  set 𝒰 := 𝓝[{x : (GSp δ hB N) 0 | ∀ m, 0 ≤ x.1 m}] x₀ with h𝒰
  have hle : 𝒰 ≤ 𝓝 x₀ := nhdsWithin_le_nhds
  have hr0 : ∀ᶠ x in 𝒰, ∀ m, 0 ≤ x.1 m := eventually_mem_nhdsWithin
  obtain ⟨π, hπ⟩ := X.exists_isParChange
  -- the maps
  have hv : Tendsto (fun x : (GSp δ hB N) 0 => x.2.2) 𝒰 (𝓝 v₀) := ((continuous_snd.comp continuous_snd).tendsto x₀).mono_left hle
  have hvr : Tendsto (fun x : (GSp δ hB N) 0 => hR.resZ hC hB κ x.2.2) 𝒰 (𝓝 v₀') := ((continuous_of_isScSmooth (hR.isScSmooth_resZ hC hB κ)).tendsto v₀).comp hv
  have hm : Tendsto (fun x : (GSp δ hB N) 0 => π (ZSp.par x.2.2)) 𝒰 (𝓝 (ZSp.par v₀')) := by
    have h1 : ZSp.par v₀' = π (ZSp.par v₀) := by rw [hπ.center, hv₀', BuildingData.IsRestr.resZ, ZSp.par_mk]
    rw [h1]
    exact (hπ.cont.tendsto _).comp ((continuous_fst.tendsto v₀).comp hv)
  obtain ⟨V, hV, hVp, hVm⟩ := exists_changePar (δ := δ) 𝔅' L' hC hvr hm (ℓ := ℓ + 1) (by linarith)
  -- the parameters
  let g₁ : (GSp δ hB N) 0 → (GSp δ hC N) 0 := fun x => ((fun i : Fin C.top => chainPar x.1 (f i) (f (i + 1))), (fun p => x.2.1 (X.resNode p)), V x)
  have hg₁ : Tendsto g₁ 𝒰 (𝓝 (((0 : Fin C.top → ℝ), (0 : FloorNode C → ℂ), v₀') : (GSp δ hC N) 0)) := by
    have h1 : Tendsto (fun x : (GSp δ hB N) 0 => x.1) 𝒰 (𝓝 0) := (continuous_fst.tendsto x₀).mono_left hle
    have h2 : Tendsto (fun x : (GSp δ hB N) 0 => x.2.1) 𝒰 (𝓝 0) := ((continuous_fst.comp continuous_snd).tendsto x₀).mono_left hle
    refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun i => ?_) (Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun p => ((continuous_apply _).tendsto _).comp h2) hV)
    exact tendsto_chainPar hr0 h1 (F.lt i i.2) ((F.le_of (i + 1) i.2).2.trans hh)
  have hvt : v₀' ∈ tgtSet 𝔅' L' hC (range L'.emb) := fun y hy => ⟨C.u y, (congrArg Prod.snd (X.center'.1 y hy)).symm⟩
  have hglue : ∀ᶠ x in 𝒰, x ∈ glueDom hB := by
    filter_upwards [hle ((isOpen_glueOpen hB).mem_nhds (mem_glueDom_of_zero (x := x₀) rfl rfl).1), hr0] with x a b using ⟨a, b⟩
  have hr1 : ∀ᶠ x in 𝒰, ∀ m, 0 ≤ (g₁ x).1 m := by
    filter_upwards [hglue] with x hx m using chainPar_nonneg hx.2 hx.1.2.1 _ _
  have hdom : ∀ {S : Set ((GSp δ hC N) 0)}, S ∈ 𝓝 (((0 : Fin C.top → ℝ), (0 : FloorNode C → ℂ), v₀') : (GSp δ hC N) 0) → ∀ᶠ x in 𝒰, g₁ x ∈ tgtDom hβ 𝔅' R' hC ∧ tgt hβ 𝔅' R' hC (g₁ x) ∈ S := fun hS => by
    filter_upwards [hg₁.eventually (eventually_tgtDom (hβ := hβ) (𝔅 := 𝔅') (R := R') (hB := hC) hvt hS), hr1] with x a b using a b
  refine ⟨fun x => tgt hβ 𝔅' R' hC (g₁ x), fun S hS => (hdom hS).mono fun x hx => hx.2, ?_⟩
  have he : 0 < Real.exp (-2 * Real.pi * (2 * ℓ + 2)) := Real.exp_pos _
  filter_upwards [hglue, hdom univ_mem, hr1, hle (eventually_at_small v₀ he), hg₁.eventually (eventually_at_small v₀' he), hVm] with x hx ⟨hd, _⟩ hr hs hs' hVx G
  refine ⟨hr, fun {k} hk {k'} hk' hemb hcyl hval => ?_⟩
  have hx₁ : g₁ x ∈ glueDom hC := mem_glueDom_of_tauDom hd.1.1
  have hx₂ : tgt hβ 𝔅' R' hC (g₁ x) ∈ glueDom hC := mem_glueDom_of_tauDom hd.2.1
  have hgp : gluePar (tgt hβ 𝔅' R' hC (g₁ x)) = gluePar (g₁ x) := gluePar_tgt _
  have hpar : ZSp.par (g₁ x).2.2 = π (ZSp.par x.2.2) := hVp x
  have hrel : X.Rel f π x (g₁ x) := ⟨fun _ => rfl, fun _ => rfl, hpar⟩
  have hlong : X.Long x (g₁ x) ℓ := by
    refine ⟨fun z _ h0 => long_of_small h0 (hs hx z ?_), fun z _ h0 => long_of_small h0 (hs' hx₁ z ?_)⟩
    · exact DropGluing.nodal_of_at_ne h0
    · exact DropGluing.nodal_of_at_ne h0
  refine ⟨⟨hx, hx₂, G, rfl, ?_, fun z hz => ?_, ?_, ?_⟩, fun y hy hyp => glueAt_tgt_mem hk' hd.1 (hgp ▸ hy) hyp⟩
  · rw [hgp]
    exact dropGluing F hf hπ hx hh G hx₁ hrel hemb hcyl
  · rw [angleOf_tgt, ← hR.angleOf_resZ hC hB X.disc κ x.2.2 z hz (X.κ_zero z hz)]
    ext w
    refine (mem_angleOf _).trans (Iff.trans ?_ (mem_angleOf _).symm)
    refine exists_congr fun hi => ?_
    have h1 : (ZSp.par (g₁ x).2.2).1 ⟨(z.1.1, z.1.2), hi⟩ = (ZSp.par (hR.resZ hC hB κ x.2.2)).1 ⟨(z.1.1, z.1.2), hi⟩ := by
      rw [hpar, BuildingData.IsRestr.resZ, ZSp.par_mk]; exact hπ.iface z hz _
    rw [h1]
  · rw [hgp]
    exact fun y hy hyℓ => X.mem_dom hx hx₁ hrel.a hℓ hlong hy hyℓ
  · intro y hy hyp hyℓ
    rw [hgp] at hy
    have hyd := X.mem_dom hx hx₁ hrel.a hℓ hlong hy hyℓ
    have hyB : ε y ∉ B.punct := fun h => hyp ((X.isRestr.punct y).1 h)
    -- the maps `V(x)` and `x.2.2 ∘ ε`
    have hnode : ∀ z ∈ (NodedSurface.sigma Y').nodalPts, z ∉ C.punct → ∀ y₁ ∈ (𝔅'.chart z).symm '' closedBall 0 1, ∀ m : NPar C, stdMap 𝔅' L' m y₁ = 0 := fun z hz hzp y₁ hy₁ m =>
      stdMap_of_notMem m fun z₁ hz₁ hcon => disjoint_left.1 (𝔅'.disjoint_disc (Or.inr hz) (Or.inl hz₁) fun e => hzp (e ▸ hz₁)) hy₁ hcon
    have hmap : ∀ y₁ ∉ C.punct, (y₁ = y ∨ ∃ z ∈ (NodedSurface.sigma Y').nodalPts, z ∉ C.punct ∧ y₁ ∈ (𝔅'.chart z).symm '' closedBall 0 1) → mapOf δ 𝔅' L' hC (g₁ x).2.2 y₁ = mapOf δ 𝔅 L hB x.2.2 (ε y₁) := fun y₁ h1 h2 => by
      refine (hVx y₁ ?_).trans (hR.mapOf_resZ hC hB X.disc X.loop κ x.2.2 h1)
      by_cases h3 : ∃ z ∈ (NodedSurface.sigma Y').nodalPts, z ∉ C.punct ∧ y₁ ∈ (𝔅'.chart z).symm '' closedBall 0 1
      · obtain ⟨z, hz, hzp, h4⟩ := h3
        exact Or.inr (by rw [hnode z hz hzp y₁ h4, hnode z hz hzp y₁ h4])
      · obtain rfl := h2.resolve_right h3
        refine Or.inl fun h4 => ?_
        obtain ⟨z, hz, w, hw, h5⟩ : ∃ z ∈ (endSystem δ hC).pts, y₁ ∈ (𝔅'.chart z).symm '' closedBall 0 (Real.exp (-2 * Real.pi * (ℓ + 1))) := by
          simp only [deep, mem_iUnion, Finite.mem_toFinset, exists_prop] at h4
          exact h4
        have hz := (mem_pts_iff hC).1 hz
        rw [mem_closedBall_zero_iff] at hw
        have hw1 : ‖w‖ ≤ 1 := hw.trans (Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos]))
        by_cases hzp : z ∈ C.punct
        · have h6 := le_norm_of_notMem hyℓ hzp hw1 h5.symm
          have h7 : Real.exp (-2 * Real.pi * (ℓ + 1)) < Real.exp (-2 * Real.pi * ℓ) := Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
          linarith
        · exact h3 ⟨z, hz.resolve_left hzp, hzp, w, mem_closedBall_zero_iff.2 hw1, h5⟩
    have key : ∀ y₁, C.floor y₁ = C.floor y → gluedShift (g₁ x).1 (flo hC y₁) + (gluedShift x.1 (flo hB (ε y)) - gluedShift (g₁ x).1 (flo hC y)) = gluedShift x.1 (flo hB (ε y₁)) := fun y₁ h1 => by
      have h2 : flo hC y₁ = flo hC y := Fin.ext h1
      have h3 : flo hB (ε y₁) = flo hB (ε y) := Fin.ext ((hf y₁).trans ((congrArg f h1).trans (hf y).symm))
      rw [h2, h3]; ring
    have h1 := X.glueAt_eq hx hx₁ hrel.a hℓ hlong hk hk' hβ hy hyp hyℓ key hmap
    have h2 := glueAt_tgt hk' hd.1 hy hyp
    have h3 := hval (ε y) hyd hyB
    rw [h2]
    refine ⟨?_, congrArg Prod.fst h1⟩
    have h4 : (glueAt β 𝔅 L hk x (ε y)).2 = (glueAt β 𝔅' L' hk' (g₁ x) y).2 := by rw [h1]; rfl
    change _ = R'.toFun _
    rw [hRR, ← h4, R.apply_of_mem h3]

end RemovalData

end SFT
