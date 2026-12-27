import SFT.Perturbation.VisibleRigidLimit
import SFT.Perturbation.VisibleRigidSame
import SFT.Perturbation.PieceLimitsDepth
import SFT.Perturbation.EndBlindSame

/-!
# Visibly close buildings in one chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 12.3 and §18.3 (perturbations which do not see the ends).

* `ChartData.exists_seq_of_iso`: for an isomorphism `F : Ψ(q) → Ψ'(w)` and `p_n → q` there are `z_n → w` and isomorphisms `Ψ_n : Ψ(p_n) → Ψ'(z_n)` which converge to `F`.
* **`ChartData.eventually_agrees_of_visible`**: let `Ψ(p_n)`, `p_n → q`, and `Ψ'(p'_n)` be glued buildings which agree, by maps `e_n`, off the parts of depth `ℓ_n → ∞`, where `p'_n` is a bounded sequence of a chart `X'` with the weak limit `q'`. Then for large `n` there are
  a parameter `z` close to `ρ(q')` and an isomorphism `Ψ(p_n) → Ψ'(z)`, such that `Ψ'(z)` and `Ψ'(p'_n)` have the same domain, by `[y] ↦ [y]`, and agree to a given depth `L` at the punctures; and `e_n` is the given isomorphism followed by `[y] ↦ [y]`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

namespace ChartData

variable {X X' : ChartData δ}

/-- The isomorphism of a transition with the source `p`. -/
theorem exists_trIsoAt {hX : X.IsFull} {hX' : X'.IsFull} (b : (X.uniformizer hX).Trans (X'.uniformizer hX')) {p : X.Sp 0} (hp : p ∈ X.O) (h : trSrc b = ULift.up ⟨p, hp⟩) :
    ∃ Ψ : Building.Iso (glued p hp) (glued (trTgt b).down.1 (trTgt b).down.2), ∀ y y', trRel b y y' → Ψ.φ.φ (pr p y) = pr (trTgt b).down.1 y' := by
  have key : ∀ x : X.Space, trSrc b = x → ∃ Ψ : Building.Iso (glued x.down.1 x.down.2) (glued (trTgt b).down.1 (trTgt b).down.2), ∀ y y', trRel b y y' → Ψ.φ.φ (pr x.down.1 y) = pr (trTgt b).down.1 y' := by
    rintro _ rfl
    exact ⟨trIso b, fun _ _ h => h⟩
  exact key (ULift.up ⟨p, hp⟩) h

/-- The transition given by an isomorphism. -/
def isoTrans (hX : X.IsFull) (hX' : X'.IsFull) (x : X.Space) (x' : X'.Space) (F : Building.Iso (glued x.down.1 x.down.2) (glued x'.down.1 x'.down.2)) : (X.uniformizer hX).Trans (X'.uniformizer hX') :=
  ⟨x, (⟨_, _, F⟩, name x.down.1, name x'.down.1), x', rfl, rfl⟩

theorem isoTrans_rel (hX : X.IsFull) (hX' : X'.IsFull) (x : X.Space) (x' : X'.Space) (F : Building.Iso (glued x.down.1 x.down.2) (glued x'.down.1 x'.down.2)) (y : (NodedSurface.sigma X.Y).S) (y' : (NodedSurface.sigma X'.Y).S) :
    trRel (isoTrans hX hX' x x' F) y y' ↔ F.φ.φ (pr x.down.1 y) = pr x'.down.1 y' := Iff.rfl

/-- A germ of transitions through a given isomorphism, along a sequence. -/
theorem exists_seq_of_iso_space [CompactSpace Q] (hX : X.IsFull) (hX' : X'.IsFull) (x₀ : X.Space) (w : X'.Space) (F : Building.Iso (glued x₀.down.1 x₀.down.2) (glued w.down.1 w.down.2)) {ι : Type} {𝒰 : Ultrafilter ι}
    (x : ι → X.Space) (hx : Tendsto x 𝒰 (𝓝 x₀)) :
    ∃ b : ι → (X.uniformizer hX).Trans (X'.uniformizer hX'), Tendsto (fun n => trTgt (b n)) 𝒰 (𝓝 w) ∧ (∀ᶠ n in 𝒰, trSrc (b n) = x n) ∧
      ∀ (c : X.I) (y : (X.Y c).S) (y' : ι → (X.Y c).S), (⟨c, y⟩ : (NodedSurface.sigma X.Y).S) ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x₀.down.1.1) → y ∉ General.nodalPts (X.Y c) → Tendsto y' 𝒰 (𝓝 y) →
        ∀ c' (v : (X'.Y c').S), v ∉ (X'.𝓕.S.G c').𝒟.union → F.φ.φ (pr x₀.down.1 ⟨c, y⟩) = pr w.down.1 ⟨c', v⟩ →
          ∃ v' : ι → (X'.Y c').S, Tendsto v' 𝒰 (𝓝 v) ∧ ∀ᶠ n in 𝒰, trRel (b n) ⟨c, y' n⟩ ⟨c', v' n⟩ := by
  obtain ⟨S, Φ, W, hS, hmem, h0, hsrc, hsm, -⟩ := exists_smoothGerm_sameOff (isoTrans hX hX' x₀ w F)
  have hmem : x₀ ∈ S := hmem
  have h0 : Φ x₀ = isoTrans hX hX' x₀ w F := h0
  have h2 := (hsm.continuousAt_tgt hS hmem).tendsto.comp hx
  have h3 : trTgt (Φ x₀) = w := congrArg trTgt h0
  refine ⟨fun n => Φ (x n), by rw [← h3]; exact h2, (hx.eventually (hS.mem_nhds hmem)).mono fun n hn => hsrc _ hn, ?_⟩
  intro c y y' hy hyn hy' c' v hv hFv
  obtain ⟨c₁, y₁, k1, k2, k3⟩ := hsm.exists_tendsto (x₀ := x₀) hmem (c := c) (y := y) (by rw [h0]; exact hy) hyn
  have k2 : trRel (Φ x₀) ⟨c, y⟩ ⟨c₁, y₁⟩ := k2
  rw [h0] at k1 k2
  have k4 : (⟨c', v⟩ : (NodedSurface.sigma X'.Y).S) = ⟨c₁, y₁⟩ := MultiDisks.eq_of_proj_eq (X'.𝓕.agrees_parO w.down.1) (mem_dom_of_core hv w.down.1) k1 (hFv.symm.trans k2)
  obtain rfl : c' = c₁ := congrArg Sigma.fst k4
  obtain rfl : v = y₁ := sigma_mk_injective (β := fun c => (X'.Y c).S) k4
  obtain ⟨v', k5, k6⟩ := k3 hx hy'
  exact ⟨v', k5, k6.mono fun n a => a.2⟩

/-- **Isomorphisms close to a given one**: for `F : Ψ(q) → Ψ'(w)` and `p_n → q` there are `z_n → w` and, for large `n`, isomorphisms `Ψ_n : Ψ(p_n) → Ψ'(z_n)`, which converge to `F` at the points which are not nodal. -/
theorem exists_seq_of_iso [CompactSpace Q] (hX : X.IsFull) (hX' : X'.IsFull) {q : X.Sp 0} (hq : q ∈ X.O) {w : X'.Sp 0} (hw : w ∈ X'.O) (F : Building.Iso (glued q hq) (glued w hw)) {ι : Type} {𝒰 : Ultrafilter ι}
    {p : ι → X.Sp 0} (hp : ∀ n, p n ∈ X.O) (hl : Tendsto p 𝒰 (𝓝 q)) :
    ∃ (z : ι → X'.Sp 0) (hz : ∀ n, z n ∈ X'.O) (G : Set ι) (Ψ : ∀ n ∈ G, Building.Iso (glued (p n) (hp n)) (glued (z n) (hz n))), Tendsto z 𝒰 (𝓝 w) ∧ (∀ᶠ n in 𝒰, n ∈ G) ∧
      ∀ (c : X.I) (y : (X.Y c).S) (y' : ι → (X.Y c).S), (⟨c, y⟩ : (NodedSurface.sigma X.Y).S) ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q.1) → y ∉ General.nodalPts (X.Y c) → Tendsto y' 𝒰 (𝓝 y) →
        ∀ c' (v : (X'.Y c').S), v ∉ (X'.𝓕.S.G c').𝒟.union → F.φ.φ (pr q ⟨c, y⟩) = pr w ⟨c', v⟩ →
          ∃ v' : ι → (X'.Y c').S, Tendsto v' 𝒰 (𝓝 v) ∧ ∀ᶠ n in 𝒰, ∀ hn : n ∈ G, (Ψ n hn).φ.φ (pr (p n) ⟨c, y' n⟩) = pr (z n) ⟨c', v' n⟩ := by
  obtain ⟨b, h1, h2, h3⟩ := exists_seq_of_iso_space hX hX' (ULift.up ⟨q, hq⟩) (ULift.up ⟨w, hw⟩) F (𝒰 := 𝒰) (fun n => ULift.up ⟨p n, hp n⟩) (X.isInducing_val.tendsto_nhds_iff.2 hl)
  choose Ψ hΨ using fun (n : ι) (hn : trSrc (b n) = ULift.up ⟨p n, hp n⟩) => exists_trIsoAt (b n) (hp n) hn
  refine ⟨fun n => (trTgt (b n)).down.1, fun n => (trTgt (b n)).down.2, {n | trSrc (b n) = ULift.up ⟨p n, hp n⟩}, Ψ, (X'.isInducing_val.continuous.tendsto _).comp h1, h2, ?_⟩
  intro c y y' hy hyn hy' c' v hv hFv
  obtain ⟨v', k5, k6⟩ := h3 c y y' hy hyn hy' c' v hv hFv
  exact ⟨v', k5, k6.mono fun n a hn => hΨ n hn _ _ a⟩

/-- The case that the isomorphisms `Ψ_n` are given for all `n`. -/
theorem eventually_agrees_of_seq [CompactSpace Q] {q : X.Sp 0} (hq : q ∈ X.O) {w : X'.Sp 0} (hw : w ∈ X'.O) {ι : Type} {𝒰 : Ultrafilter ι}
    {p : ι → X.Sp 0} (hp : ∀ n, p n ∈ X.O) (hl : Tendsto p 𝒰 (𝓝 q)) {z : ι → X'.Sp 0} (hz : ∀ n, z n ∈ X'.O) (hlz : Tendsto z 𝒰 (𝓝 w)) (Ψ : ∀ n, Building.Iso (glued (p n) (hp n)) (glued (z n) (hz n)))
    {p' : ι → X'.Sp 0} (hp' : ∀ n, p' n ∈ X'.O) {ℓ : ι → ℝ} (hℓ : Tendsto ℓ 𝒰 atTop) (e : ∀ n, (glued (p n) (hp n)).dom.Iso (glued (p' n) (hp' n)).dom)
    (hi : ∀ᶠ n in 𝒰, BuildingData.AgreesAlong (e n) (glued (p n) (hp n)).data (glued (p' n) (hp' n)).data (hidden (p n) (ℓ n)))
    (hb : ∀ c' (v : (X'.Y c').S), v ∉ (X'.𝓕.S.G c').𝒟.union → (⟨c', v⟩ : (NodedSurface.sigma X'.Y).S) ∉ X'.B.punct → ∀ v' : ι → (X'.Y c').S, Tendsto v' 𝒰 (𝓝 v) →
      ∃ (ζ : ∀ n, (glued (p n) (hp n)).dom.S) (y' : ι → (X'.Y c').S), Tendsto y' 𝒰 (𝓝 v) ∧ ∀ᶠ n in 𝒰, (Ψ n).φ.φ (ζ n) = pr (z n) ⟨c', y' n⟩ ∧ (e n).φ (ζ n) = pr (p' n) ⟨c', v' n⟩ ∧ ζ n ∉ hidden (p n) (ℓ n))
    {d : X'.Srf.S → OpenPartialHomeomorph X'.Srf.S ℂ} (hd : ∀ z ∈ X'.B.punct, X'.Srf.IsHolChart (d z) z) (L : ℝ) :
    ∀ᶠ n in 𝒰, AgreesToDepthNeck d L ⟨z n, hz n⟩ ⟨p' n, hp' n⟩ ∧ ∀ y ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (z n).1), (e n).φ ((Ψ n).φ.φ.symm (pr (z n) y)) = pr (p' n) y := by
  have hag : ∀ᶠ n in 𝒰, BuildingData.AgreesAlong ((Ψ n).symm.φ.trans (e n)) (glued (z n) (hz n)).data (glued (p' n) (hp' n)).data ((Ψ n).symm.φ.φ ⁻¹' hidden (p n) (ℓ n)) :=
    hi.mono fun n he => (((Ψ n).symm.agreesAlong le_rfl (δ.δ 0).pos (δ.δ 0).lt ∅).trans he).mono (union_subset (empty_subset _) Subset.rfl)
  have hsame := eventually_same_of_along (𝒰 := 𝒰) hz hp' hw hlz (fun n => (Ψ n).symm.φ.trans (e n)) hag fun c v hv hvp v' hv' => by
    obtain ⟨ζ, y', h1, h2⟩ := hb c v hv hvp v' hv'
    refine ⟨y', h1, h2.mono fun n a => ?_⟩
    have h3 : (Ψ n).symm.φ.φ (pr (z n) ⟨c, y' n⟩) = ζ n := (congrArg (Ψ n).φ.φ.symm a.1.symm).trans ((Ψ n).φ.φ.symm_apply_apply _)
    exact ⟨(congrArg (e n).φ h3).trans a.2.1, fun h => a.2.2 (h3 ▸ h)⟩
  -- the depths
  obtain ⟨C, hC, hCd⟩ := exists_discPart_subset (X := X'.Srf) X'.hB.finite_punct (d := X'.𝓕.𝔅.chart) (d' := d) (fun z _ => X'.isHolChart_discs z) hd
  have hmap := (glueSeq_of_tendsto hp hq hl).hidden_map X.hβ X'.hβ (glueSeq_of_tendsto hz hw hlz) (isBuilding hq) (isBuilding hw) (.of_forall fun n => isBuilding (hp n)) (.of_forall fun n => isBuilding (hz n))
    (fun n => (Ψ n).φ) (.of_forall fun n => (Ψ n).rel) hℓ (max L 0 + C)
  filter_upwards [hag, hsame, hmap] with n a1 a2 a3
  refine ⟨⟨?_, _, a2.2, a1.mono fun ζ hζ => ?_⟩, a2.2⟩
  · have h1 : gluePar (z n).1 = gluePar (p' n).1 := by
      rw [BuildingFamily.gluePar_eq (glueReg (hz n)) (goodAt (hz n)).param, BuildingFamily.gluePar_eq (glueReg (hp' n)) (goodAt (hp' n)).param, a2.1]
    change MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (z n).1) = MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (p' n).1)
    rw [h1]
  · have h3 : (Ψ n).φ.φ ((Ψ n).symm.φ.φ ζ) = ζ := (Ψ n).φ.φ.apply_symm_apply ζ
    exact fun y hy he => discPart_anti _ _ (le_max_left L 0) ((hCd _ (le_max_right L 0)).1 (a3 _ hζ y hy (he.trans h3.symm)))

/-- **Visibly close buildings in one chart**: if `Ψ(p_n)`, `p_n → q`, and `Ψ'(p'_n)` agree by `e_n` off the parts of depth `ℓ_n → ∞`, then for large `n` the map `e_n` is an isomorphism `Ψ(p_n) → Ψ'(z)` with `z` close to `ρ(q')`, followed by `[y] ↦ [y]`; and `Ψ'(z)` and `Ψ'(p'_n)`
have the same domain and agree to depth `L` at the punctures. -/
theorem eventually_agrees_of_visible [CompactSpace Q] (hX : X.IsFull) (hX' : X'.IsFull) {ι : Type} {𝒰 : Ultrafilter ι} {p : ι → X.Sp 0} (hp : ∀ n, p n ∈ X.O) {q : X.Sp 0} (hq : q ∈ X.O) (hl : Tendsto p 𝒰 (𝓝 q))
    {p' : ι → X'.Sp 0} (hp' : ∀ n, p' n ∈ X'.O) {q' : X'.Sp 0} (hq' : q' ∈ X'.retr.U) (h : GlueTendsto 𝒰 (fun n => (p' n).1) q'.1) (h' : Tendsto (fun n => (p' n).2) 𝒰 (𝓝 q'.2))
    {ℓ : ι → ℝ} (hℓ : Tendsto ℓ 𝒰 atTop) (e : ∀ n, (glued (p n) (hp n)).dom.Iso (glued (p' n) (hp' n)).dom)
    (hi : ∀ᶠ n in 𝒰, BuildingData.AgreesAlong (e n) (glued (p n) (hp n)).data (glued (p' n) (hp' n)).data (hidden (p n) (ℓ n)))
    (hO : X'.retr q' ∈ X'.O) (hinv : (glued (X'.retr q') hO).inv = (glued q hq).inv)
    {d : X'.Srf.S → OpenPartialHomeomorph X'.Srf.S ℂ} (hd : ∀ z ∈ X'.B.punct, X'.Srf.IsHolChart (d z) z) (L : ℝ) {N : Set (X'.Sp 0)} (hN : N ∈ 𝓝 (X'.retr q')) :
    ∀ᶠ n in 𝒰, ∃ (z : X'.Sp 0) (hz : z ∈ X'.O) (Ψ : Building.Iso (glued (p n) (hp n)) (glued z hz)), z ∈ N ∧ AgreesToDepthNeck d L ⟨z, hz⟩ ⟨p' n, hp' n⟩ ∧
      ∀ y ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar z.1), (e n).φ (Ψ.φ.φ.symm (pr z y)) = pr (p' n) y := by
  classical
  obtain ⟨F, hF⟩ := exists_iso_of_visible_points hp hq hl hp' hq' h h' hℓ e hi hO hinv
  obtain ⟨z, hz, G, Ψ, hlz, hG, hpt⟩ := exists_seq_of_iso hX hX' hq hO F hp hl
  obtain ⟨n₀, hn₀⟩ := hG.exists
  obtain ⟨r, hrG, hrn⟩ : ∃ r : ι → ι, (∀ n, r n ∈ G) ∧ ∀ᶠ n in 𝒰, r n = n :=
    ⟨fun n => if n ∈ G then n else n₀, fun n => by by_cases h : n ∈ G <;> simp [h, hn₀], hG.mono fun n h => if_pos h⟩
  have hr : Tendsto r 𝒰 𝒰 := tendsto_id.congr' (hrn.mono fun n h => h.symm)
  have key := eventually_agrees_of_seq (𝒰 := 𝒰) hq hO (p := fun n => p (r n)) (fun n => hp (r n)) (hl.comp hr) (z := fun n => z (r n)) (fun n => hz (r n)) (hlz.comp hr) (fun n => Ψ (r n) (hrG n))
    (p' := fun n => p' (r n)) (fun n => hp' (r n)) (ℓ := fun n => ℓ (r n)) (hℓ.comp hr) (fun n => e (r n)) (hr.eventually hi) (fun c' v hv hvp v' hv' => by
      obtain ⟨c, y, y', a1, a2, a3, a4, a5⟩ := hF c' v hv hvp v' hv'
      obtain ⟨v'', b1, b2⟩ := hpt c y y' a1 a2 a3 c' v hv a4
      refine ⟨fun n => pr (p (r n)) ⟨c, y' (r n)⟩, fun n => v'' (r n), b1.comp hr, ?_⟩
      filter_upwards [hr.eventually a5, hr.eventually b2, hrn] with n k1 k2 k3
      exact ⟨k2 (hrG n), k1.1.trans (congrArg (fun m => pr (p' (r n)) ⟨c', v' m⟩) k3), k1.2⟩) hd L
  filter_upwards [key, hrn, hr.eventually (hlz.eventually hN)] with n k1 k2 k3
  have k4 : ∃ (z : X'.Sp 0) (hz : z ∈ X'.O) (Ψ : Building.Iso (glued (p (r n)) (hp (r n))) (glued z hz)), z ∈ N ∧ AgreesToDepthNeck d L ⟨z, hz⟩ ⟨p' (r n), hp' (r n)⟩ ∧
      ∀ y ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar z.1), (e (r n)).φ (Ψ.φ.φ.symm (pr z y)) = pr (p' (r n)) y := ⟨z (r n), hz (r n), Ψ (r n) (hrG n), k3, k1.1, k1.2⟩
  rwa [k2] at k4

end ChartData

end SFT
