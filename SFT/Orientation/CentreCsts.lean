import SFT.Orientation.NeckChartStack
import SFT.Orientation.NeckCstsFloors
import SFT.Orientation.NeckFloorsRead
import SFT.Orientation.FloorExample

/-!
# The constants of the two floors are the constants of the centre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Bourgeois–Mohnke, *Coherent orientations in symplectic field theory*, §3.

The constants `k` of the necks are extended to the building at the centre of a chart by fields `b₀ k` (`exists_glued_chart`). On each floor the coordinates of the constants (`floorSurfOr_csts`, `ChartData.exists_partCsts`, `ChartData.exists_factor_part_csts`) may use any fields with the properties `IsCstValues`. Here the restrictions of the same `b₀` to the floors are used.

* **`EndFrames.exists_limFrames`**: for frames `Λ` over an end, the limit of the inverse maps follows from the limit of `Λ`. So the frames of the necks may be used in `LimFrames`.
* `ChartData.IsCentreCsts`: the properties of `b₀`, its forms and the frames of the necks. **`ChartData.exists_isCentreCsts`**: the data of a chart have them.
* **`ChartData.IsCentreCsts.values`**: the restrictions of `b₀` to the floors have the properties `IsCstValues`, with the restrictions of the forms.
* `ChartData.IsIfaceCoord`: the coordinates `ζ` of the constants at the interface.
* **`ChartData.IsCentreCsts.exists_partCsts`**: coordinates `T` of both floors, in which `(v, k)` is the section `v + b₀ k`. The orientations of the floors have the form for the gluing in them. The coordinates are not changed after this, so there is no further determinant.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold
open SFT.Fredholm (Ambient SmLoop SumV sumCS sumSmLoop kerLoops)

noncomputable section

namespace SFT.Orientation

/-! ## 1. The limit of the inverse maps -/

section Inverse

variable {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable (V) in
/-- The inverse near `1`, multiplied by a cut-off function: a smooth map on all endomorphisms. -/
theorem exists_cutInverse : ∃ φ : (V →L[ℝ] V) → V →L[ℝ] V, ContDiff ℝ ∞ φ ∧ ∀ᶠ r in 𝓝 (1 : V →L[ℝ] V), IsUnit r ∧ φ r = Ring.inverse r := by
  have hu : {r : V →L[ℝ] V | IsUnit r} ∈ 𝓝 (1 : V →L[ℝ] V) := Units.isOpen.mem_nhds isUnit_one
  obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hu
  let χ : ContDiffBump (1 : V →L[ℝ] V) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  refine ⟨fun r => χ r • Ring.inverse r, contDiff_iff_contDiffAt.2 fun r => ?_, ?_⟩
  · by_cases hr : r ∈ tsupport χ
    · rw [χ.tsupport_eq] at hr
      obtain ⟨u, rfl⟩ := hb hr
      exact χ.contDiffAt.smul (contDiffAt_ringInverse ℝ u)
    · refine (contDiffAt_const (c := (0 : V →L[ℝ] V))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hr] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
  · filter_upwards [hu, χ.eventuallyEq_one] with r h1 h2
    exact ⟨h1, by rw [h2]; exact one_smul ℝ _⟩

/-- **The limit of the inverse matrices.** Let `G → g` and `L₀ → l` with `l g = 1`, with all derivatives and with the weight `δ`. If `L₀ = (L₀ G) L` near the end, then `L → l` in the same sense. -/
theorem end_inverse {k : ℕ} {δ : ℝ} (hk : 2 ≤ k) (hδ : 0 < δ) {G : ℝ × ℝ → V →L[ℝ] F} {L₀ L : ℝ × ℝ → F →L[ℝ] V} {g : ℝ → V →L[ℝ] F} {l : ℝ → F →L[ℝ] V} (hG : P1WiEnd k δ fun p => G p - g p.2) (hL : P1WiEnd k δ fun p => L₀ p - l p.2)
    (sg : ContDiff ℝ ∞ g) (sl : ContDiff ℝ ∞ l) (pg : ∀ t, g (t + 1) = g t) (pl : ∀ t, l (t + 1) = l t) (hlg : ∀ t v, l t (g t v) = v) {s : ℝ} (h : ∀ p : ℝ × ℝ, s ≤ p.1 → ∀ w, L₀ p (G p (L p w)) = L₀ p w) : P1WiEnd k δ fun p => L p - l p.2 := by
  obtain ⟨φ, hφ, h1⟩ := exists_cutInverse V
  let T : (V →L[ℝ] F) × (F →L[ℝ] V) → F →L[ℝ] V := fun q => φ (q.2 ∘L q.1) ∘L q.2
  have hT : ContDiff ℝ ∞ T := (hφ.comp (contDiff_snd.clm_comp contDiff_fst)).clm_comp contDiff_snd
  let w : ℝ → (V →L[ℝ] F) × (F →L[ℝ] V) := fun t => (g t, l t)
  have hp : P1WiEnd k δ fun p => (G p, L₀ p) - w p.2 := by
    refine ((hG.clm (ContinuousLinearMap.inl ℝ (V →L[ℝ] F) (F →L[ℝ] V))).add (hL.clm (ContinuousLinearMap.inr ℝ (V →L[ℝ] F) (F →L[ℝ] V)))).congr (s₁ := s) fun p _ => ?_
    exact Prod.ext (add_zero _) (zero_add _)
  have hw1 : ∀ t, l t ∘L g t = 1 := fun t => ContinuousLinearMap.ext fun v => hlg t v
  have h2 : P1WiEnd k δ fun p => T (G p, L₀ p) - T (w p.2) := end_of_scalar hδ.le fun ℓ => by
    refine (end_comp_sub hk hp (sg.prodMk sl) (fun t => Prod.ext (pg t) (pl t)) (ℓ.contDiff.comp hT)).congr (s₁ := s) fun p _ => ?_
    exact (map_sub ℓ _ _).symm
  -- near the end `L₀ G` is near `1`
  have h3 : ∀ᶠ p in comap Prod.fst atTop, IsUnit (L₀ p ∘L G p) ∧ φ (L₀ p ∘L G p) = Ring.inverse (L₀ p ∘L G p) := by
    have b1 : P1WiEnd k δ fun p => (fun q : (V →L[ℝ] F) × (F →L[ℝ] V) => q.2 ∘L q.1) (G p, L₀ p) - (fun q : (V →L[ℝ] F) × (F →L[ℝ] V) => q.2 ∘L q.1) (w p.2) := end_of_scalar hδ.le fun ℓ => by
      refine (end_comp_sub hk hp (sg.prodMk sl) (fun t => Prod.ext (pg t) (pl t)) (ℓ.contDiff.comp (contDiff_snd.clm_comp contDiff_fst))).congr (s₁ := s) fun p _ => ?_
      exact (map_sub ℓ _ _).symm
    have b2 := (tendsto_of_end hk hδ b1).add_const (1 : V →L[ℝ] V)
    rw [zero_add] at b2
    refine (b2.congr fun p => ?_).eventually h1
    change L₀ p ∘L G p - l p.2 ∘L g p.2 + 1 = _
    rw [hw1, sub_add_cancel]
  obtain ⟨S, hS, hS'⟩ := mem_comap.1 h3
  obtain ⟨s', hs'⟩ := mem_atTop_sets.1 hS
  refine h2.congr (s₁ := max s s') fun p hp' => ?_
  obtain ⟨⟨u, hu⟩, a2⟩ := hS' (hs' p.1 ((le_max_right _ _).trans hp') : p ∈ Prod.fst ⁻¹' S)
  have c1 : T (w p.2) = l p.2 := by
    change φ (l p.2 ∘L g p.2) ∘L l p.2 = _
    rw [hw1, h1.self_of_nhds.2, Ring.inverse_one]; rfl
  have c2 : T (G p, L₀ p) = L p := by
    change φ (L₀ p ∘L G p) ∘L L₀ p = _
    have c3 : L₀ p = (L₀ p ∘L G p) ∘L L p := ContinuousLinearMap.ext fun v => (h p ((le_max_left _ _).trans hp') v).symm
    rw [a2, ← hu, Ring.inverse_unit]
    rw [← hu] at c3
    conv_lhs => rw [c3]
    exact ContinuousLinearMap.ext fun v => congrArg (fun r : V →L[ℝ] V => r (L p v)) u.inv_mul
  rw [c1, c2]

end Inverse

/-! ## 2. Frames, and the constants on the parts of a surface -/

section Frames

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {𝒜 : Ambient J Φ}
  {X : NodedSurface} {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q} {h : W.IsSmoothCylMap J.Jtilde a u} {𝒪 : OrbitData W J a u}

set_option maxHeartbeats 1600000 in
/-- **The limit of the inverse maps follows from that of the frames**: frames `Λ` which tend to the trivialization of the orbit satisfy both conditions of `LimFrames`. -/
theorem EndFrames.exists_limFrames (L : EndFrames 𝒜 h 𝒪) : ∃ L' : LimFrames 𝒜 h 𝒪, L'.Θ = L.Θ := by
  obtain ⟨L₀⟩ := LimFrames.nonempty 𝒜 h 𝒪
  refine ⟨⟨L.Θ, L.at_x, L.mem, L.cx, L.loop, L.chart, L.limG, fun x k m => ?_⟩, rfl⟩
  have hR := (𝒪.end_ x).reeb
  have hF := 𝒪.isFor x
  have hφ : (L.Θ x).φ = (L₀.Θ x).φ := (L.chart x).trans (L₀.chart x).symm
  have hx : (L.Θ x).x = (L₀.Θ x).x := (L.at_x x).trans (L₀.at_x x).symm
  have hG := L.limG x (k + 2) m
  have hL := L₀.limL x (k + 2) m
  rw [← hx, ← hφ] at hL
  obtain ⟨s, hs⟩ := (L.Θ x).exists_ge ((L.Θ x).isOpen.mem_nhds (L.mem x))
  obtain ⟨s', hs'⟩ := (L₀.Θ x).exists_ge ((L₀.Θ x).isOpen.mem_nhds (L₀.mem x))
  have sg : ContDiff ℝ ∞ fun t : ℝ => oG 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * t) := LimFrames.smooth_rate (contDiff_oG (P := 𝒪.P x) (ψ := 𝒪.ψ x) 𝒜) (𝒪.sk x)
  have sl : ContDiff ℝ ∞ fun t : ℝ => oL 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * t) := LimFrames.smooth_rate (contDiff_oL (P := 𝒪.P x) (ψ := 𝒪.ψ x) 𝒜) (𝒪.sk x)
  have hlg : ∀ (t : ℝ) v, oL 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * t) (oG 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * t) v) = v := fun t v => oL_oG 𝒜 hR hF _ v
  have key : ∀ p : ℝ × ℝ, max s s' ≤ p.1 → ∀ w, (L₀.Θ x).Λ' (X.polar (L.Θ x).φ p) ((L.Θ x).Λ (X.polar (L.Θ x).φ p) ((L.Θ x).Λ' (X.polar (L.Θ x).φ p) w)) = (L₀.Θ x).Λ' (X.polar (L.Θ x).φ p) w := fun p hp w => by
    obtain ⟨-, a2, a3⟩ := hs p ((le_max_left _ _).trans hp)
    obtain ⟨-, b2, b3⟩ := hs' p ((le_max_right _ _).trans hp)
    rw [← hφ] at b2 b3
    rw [(L.Θ x).proj _ a2 a3, ← (L₀.Θ x).proj _ b2 b3, (L₀.Θ x).inv _ b2 b3]
  have pg : ∀ t : ℝ, oG 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * (t + 1)) = oG 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * t) := LimFrames.oG_per x
  have pl : ∀ t : ℝ, oL 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * (t + 1)) = oL 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * t) := LimFrames.oL_per x
  have hfin := end_inverse (G := fun p => (L.Θ x).Λ (X.polar (L.Θ x).φ p)) (L₀ := fun p => (L₀.Θ x).Λ' (X.polar (L.Θ x).φ p)) (L := fun p => (L.Θ x).Λ' (X.polar (L.Θ x).φ p)) (g := fun t => oG 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * t)) (l := fun t => oL 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * t))
    (Nat.le_add_left 2 k) (W.w_pos m _) hG hL sg sl pg pl hlg key
  exact hfin.mono (Nat.le_add_right k 2)

/-- **The values of the constants on the parts of a surface**, from the values `b₀` on the whole surface. The two systems `W'` and `W` are equal; the frames `Θ` of the necks are given over `W'`, the parts over `W`. The puncture `x i j` is the point of the neck `j` on the part `i`, at the side `!i`. -/
theorem exists_cstValues_of_eq {W' : EndSystem X} (eW : W' = W) {h' : W'.IsSmoothCylMap J.Jtilde a u} {𝒰 : W.Partition Bool} {𝒪' : OrbitData W' J a u} (hO : HEq 𝒪' 𝒪) (L' : EndFrames 𝒜 h' 𝒪') {N : ℕ} {S : Fin N → SmLoop (GWMemoir.StdE (n - 1))}
    {Θ : Bool → Fin N → (mapBundle 𝒜 h').Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 a u)} {x' : Bool → Fin N → W'.Γ} (hL : ∀ b j, L'.Θ (x' b j) = Θ b j) {x : ∀ i, Fin N → (𝒰.sys i).Γ} (hx : ∀ i j, 𝒰.val i (x i j).1 = (x' (!i) j).1)
    {b₀ : X.S → NeckSurf.Csts (fun _ => sumCS (stdCS (n - 1))) (fun j => sumSmLoop (S j)) →ₗ[ℝ] ℝ × (ι → ℝ)} {R₀ : ℝ}
    (near : ∀ k b j, ∀ p : ℝ × ℝ, R₀ - 6 < p.1 → expPolar p ∈ (Θ b j).φ.target → b₀ (X.polar (Θ b j).φ p) k = (Θ b j).Λ (X.polar (Θ b j).φ p) ((k j).1 (tt b p.2 : AddCircle (1 : ℝ))))
    (smooth : ∀ k, ∀ y ∉ W'.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) ∞ (fun y => b₀ y k) y ∧ (mapBundle 𝒜 h').P y (b₀ y k) = b₀ y k)
    (off : ∀ y ∈ W'.pts, (∀ b j, y ≠ (Θ b j).x) → ∀ᶠ z in 𝓝 y, ∀ k, b₀ z k = 0) :
    ∃ L : LimFrames 𝒜 h 𝒪, ∀ i, IsCstValues (L.part (𝒰 := 𝒰) i) (x i) (!i) (restrCst 𝒰 i b₀) := by
  subst eW
  obtain rfl := eq_of_heq hO
  obtain ⟨L, h1⟩ := L'.exists_limFrames
  refine ⟨L, fun i => isCstValues_part near smooth off i L (x i) (!i) (fun j => ?_) fun j hm => ?_⟩
  · rw [h1, show EndSystem.Partition.IsSplit.pt 𝒰 i (x i j) = x' (!i) j from Subtype.ext (hx i j)]
    exact hL _ _
  · rw [Bool.not_not, ← hL, L'.at_x] at hm
    have h2 := hx (!i) j
    rw [Bool.not_not] at h2
    have h3 := (𝒰.cover _).unique hm (show (x' i j).1 ∈ 𝒰.U (!i) by rw [← h2]; exact NodedSurface.pval_mem (hU := 𝒰.closed (!i)) (x (!i) j).1)
    cases i <;> simp at h3

/-- The forms of the constants on the parts are the images of these sections. -/
theorem cols_of_eq {W' : EndSystem X} (eW : W' = W) {h' : W'.IsSmoothCylMap J.Jtilde a u} {𝒰 : W.Partition Bool} {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] {b₀ : X.S → K →ₗ[ℝ] ℝ × (ι → ℝ)}
    (smooth : ∀ k, ∀ y ∉ W'.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) ∞ (fun y => b₀ y k) y) {c₀ : K →L[ℝ] ((mapBundle 𝒜 h').sp ℓ hℓ) m} (hc₀ : ∀ k y, (mapBundle 𝒜 h').ev hℓ m y (c₀ k) = (mapBundle 𝒜 h').cr (mapTerm 𝒜 a u) (fun z => b₀ z k) y)
    {i : Bool} {c : K →L[ℝ] ((mapBundle 𝒜 (h.restr (𝒰.sat i) (hU := 𝒰.closed i))).sp ℓ hℓ) m} (hc : ∀ k z, (mapBundle 𝒜 (h.restr (𝒰.sat i) (hU := 𝒰.closed i))).ev hℓ m z (c k) = (mapBundle 𝒜 h').ev hℓ m (𝒰.val i z) (c₀ k)) (k : K) (y : (𝒰.surf i).S) :
    (mapBundle 𝒜 (h.restr (𝒰.sat i) (hU := 𝒰.closed i))).ev hℓ m y (c k) = (mapBundle 𝒜 (h.restr (𝒰.sat i) (hU := 𝒰.closed i))).cr (mapTerm 𝒜 (fun y => a (𝒰.val i y)) fun y => u (𝒰.val i y)) (fun z => b₀ (𝒰.val i z) k) y := by
  subst eW
  obtain ⟨c', h1, h2⟩ := (isSplit_map 𝒜 h 𝒰).exists_restrForms hℓ smooth hc₀ i
  rw [hc, ← h1, h2]

end Frames

end SFT.Orientation

/-! ## 3. The two floors of a chart -/

namespace SFT.ChartData

open BuildingDisks NodedSurface EndSystem EndBundle Building Filler SecCoord SFT.Orientation SFT.Orientation.NeckSurf BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {X : ChartData δ}

/-- **The punctures of the necks on the two floors.** `x i j` is the point of the pair `e j` on the part `i`. These are all ends of the part which are no free ends of the building. The number of the pairs may be zero. -/
theorem exists_neckEnds (ht : X.B.top = 1) [IsEmpty (FloorNode X.B)] {M : ℕ} (e : Fin M ≃ Pr X.B) : ∃ x : ∀ i, Fin M → (X.floorPart.sys i).Γ,
    (∀ i, Injective (x i)) ∧ (∀ i y, X.floorPart.val i y.1 ∉ X.B.neg ∪ X.B.pos ↔ ∃ j, x i j = y) ∧ ∀ i j, X.floorPart.val i (x i j).1 = (nbΓ e (!i) j).1 := by
  let e' : Fin M ≃ IfacePair X.B := e.trans (Equiv.sumEmpty _ _)
  have he : ∀ j, e j = .inl (e' j) := fun j => ((Equiv.sumEmpty (IfacePair X.B) (FloorNode X.B)).symm_apply_apply (e j)).symm
  refine ⟨fun i j => (ifaceEquiv ht i (e' j)).1, fun i j j' h => e'.injective ((ifaceEquiv ht i).injective (Subtype.ext h)), fun i y => ⟨fun hy => ?_, ?_⟩, fun i j => ?_⟩
  · obtain ⟨z, hz⟩ := (ifaceEquiv ht i).surjective ⟨y, hy⟩
    exact ⟨e'.symm z, (congrArg (fun z => (ifaceEquiv ht i z).1) (e'.apply_symm_apply z)).trans (congrArg Subtype.val hz)⟩
  · rintro ⟨j, rfl⟩
    exact (ifaceEquiv ht i (e' j)).2
  · rw [val_ifaceEquiv]
    change _ = pairPt (e j, !!i)
    rw [he, Bool.not_not]
    cases i <;> rfl

variable {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {M : ℕ} [Fintype (endSystem δ X.hB).Γ] [∀ i, Fintype (X.floorPart.sys i).Γ]

/-- **The constants of the necks at the centre of a chart, and their columns on the floors.** `b₀` are the values of the constants at the centre, `c₀` their forms, `c i` the forms on the part `i`; `Θ` are the frames of the necks, which are frames for the orbit data `𝒪`. These are the properties of the data of `exists_glued_chart`. -/
structure IsCentreCsts (𝒪 : OrbitData (endSystem δ X.hB).free J X.B.a X.B.u) {S : Fin M → SmLoop (SumV (GWMemoir.StdE (n - 1)))} [∀ j, FiniteDimensional ℝ (kerLoops (sumCS (stdCS (n - 1))) (S j).1)] (Θ : Bool → Fin M → (mapBundle 𝒜 h.free).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 X.B.a X.B.u))
    (x : ∀ i, Fin M → (X.floorPart.sys i).Γ) (b₀ : X.Srf.S → Csts (fun _ => sumCS (stdCS (n - 1))) S →ₗ[ℝ] ℝ × (Fin X.N → ℝ)) (c : ∀ i, Csts (fun _ => sumCS (stdCS (n - 1))) S →L[ℝ] PartForm 𝒜 h i) : Prop where
  frames : ∃ (L : EndFrames 𝒜 h.free 𝒪) (x' : Bool → Fin M → (endSystem δ X.hB).free.Γ), (∀ b j, L.Θ (x' b j) = Θ b j) ∧ ∀ i j, X.floorPart.val i (x i j).1 = (x' (!i) j).1
  near : ∃ R₀ : ℝ, ∀ k b j, ∀ p : ℝ × ℝ, R₀ - 6 < p.1 → expPolar p ∈ (Θ b j).φ.target → b₀ (X.Srf.polar (Θ b j).φ p) k = (Θ b j).Λ (X.Srf.polar (Θ b j).φ p) ((k j).1 (tt b p.2 : AddCircle (1 : ℝ)))
  smooth : ∀ k, ∀ y ∉ (endSystem δ X.hB).free.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin X.N → ℝ)) ∞ (fun y => b₀ y k) y ∧ (mapBundle 𝒜 h.free).P y (b₀ y k) = b₀ y k
  off : ∀ y ∈ (endSystem δ X.hB).free.pts, (∀ b j, y ≠ (Θ b j).x) → ∀ᶠ z in 𝓝 y, ∀ k, b₀ z k = 0
  form : ∃ c₀ : Csts (fun _ => sumCS (stdCS (n - 1))) S →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0, (∀ k y, (mapBundle 𝒜 h.free).ev le_rfl 0 y (c₀ k) = (mapBundle 𝒜 h.free).cr (mapTerm 𝒜 X.B.a X.B.u) (fun z => b₀ z k) y) ∧
    ∀ i k z, (mapBundle 𝒜 (X.floorPart.restr_map h i)).ev le_rfl 0 z (c i k) = (mapBundle 𝒜 h.free).ev le_rfl 0 (X.floorPart.val i z) (c₀ k)

attribute [local instance 2000] completeSpace_kerLoops

/-- **The data of a chart are of this kind.** The hypotheses are the conclusions of `exists_glued_chart` and `exists_orbitData_pairs`, for a chart without nodes in a floor. -/
theorem exists_isCentreCsts (ht : X.B.top = 1) [IsEmpty (FloorNode X.B)] (e : Fin M ≃ Pr X.B) {T : ∀ j, PairFrameAt 𝒜 h j} {μ : Marking X} {𝒪 : OrbitData (endSystem δ X.hB).free J X.B.a X.B.u} (hP : IsPairData μ 𝒪) (hT : ∀ j, IsFitted 𝒜 h (T j)) (hj : IsMarked μ T)
    {b₀ : X.Srf.S → Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →ₗ[ℝ] ℝ × (Fin X.N → ℝ)} {R₀ : ℝ}
    (near : ∀ k b i, ∀ p : ℝ × ℝ, R₀ - 6 < p.1 → expPolar p ∈ (nbF e T b i).φ.target → b₀ (X.Srf.polar (nbF e T b i).φ p) k = (nbF e T b i).Λ (X.Srf.polar (nbF e T b i).φ p) ((k i).1 (tt b p.2 : AddCircle (1 : ℝ))))
    (smooth : ∀ k, ∀ y ∉ (endSystem δ X.hB).free.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin X.N → ℝ)) ∞ (fun y => b₀ y k) y ∧ (mapBundle 𝒜 h.free).P y (b₀ y k) = b₀ y k)
    (off : ∀ x ∈ (endSystem δ X.hB).free.pts, (∀ b i, x ≠ (nbF e T b i).x) → ∀ᶠ y in 𝓝 x, ∀ k, b₀ y k = 0)
    {c₀ : Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0} (hc₀ : ∀ k y, (mapBundle 𝒜 h.free).ev le_rfl 0 y (c₀ k) = (mapBundle 𝒜 h.free).cr (mapTerm 𝒜 X.B.a X.B.u) (fun z => b₀ z k) y) :
    ∃ (x : ∀ i, Fin M → (X.floorPart.sys i).Γ) (c : ∀ i, Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →L[ℝ] PartForm 𝒜 h i),
      (∀ i, Injective (x i)) ∧ (∀ i y, X.floorPart.val i y.1 ∉ X.B.neg ∪ X.B.pos ↔ ∃ j, x i j = y) ∧ (∀ i j, X.floorPart.val i (x i j).1 = (nbΓ e (!i) j).1) ∧
      (∀ i k z, (mapBundle 𝒜 (X.floorPart.restr_map h i)).ev le_rfl 0 z (c i k) = (mapBundle 𝒜 h.free).ev le_rfl 0 (X.floorPart.val i z) (c₀ k)) ∧ IsCentreCsts 𝒪 (nbF e T) x b₀ c := by
  obtain ⟨x, h1, h2, h3⟩ := exists_neckEnds ht e
  obtain ⟨c, hc⟩ := exists_partCols (h := h) c₀
  obtain ⟨L, hL⟩ := exists_endFrames_pairs e hP hT hj
  exact ⟨x, c, h1, h2, h3, hc, ⟨L, nbΓ e, hL, h3⟩, ⟨R₀, near⟩, smooth, off, ⟨c₀, hc₀, hc⟩⟩

/-- **On each floor the constants are the restrictions of `b₀`**: these have the properties `IsCstValues` for frames which come from the building, and the forms `c i`. -/
theorem IsCentreCsts.values [IsEmpty (FloorNode X.B)] {𝒪 : OrbitData (endSystem δ X.hB).free J X.B.a X.B.u} {S : Fin M → SmLoop (GWMemoir.StdE (n - 1))} [∀ j, FiniteDimensional ℝ (kerLoops (sumCS (stdCS (n - 1))) (sumSmLoop (S j)).1)]
    {Θ : Bool → Fin M → (mapBundle 𝒜 h.free).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 X.B.a X.B.u)} {x : ∀ i, Fin M → (X.floorPart.sys i).Γ} {b₀ : X.Srf.S → Csts (fun _ => sumCS (stdCS (n - 1))) (fun j => sumSmLoop (S j)) →ₗ[ℝ] ℝ × (Fin X.N → ℝ)}
    {c : ∀ i, Csts (fun _ => sumCS (stdCS (n - 1))) (fun j => sumSmLoop (S j)) →L[ℝ] PartForm 𝒜 h i} (hb : IsCentreCsts 𝒪 Θ x b₀ c) :
    ∃ L : ∀ i, LimFrames 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) i), ∀ i, IsCstValues (L i) (x i) (!i) (restrCst X.floorPart i b₀) ∧
      ∀ k y, (mapBundle 𝒜 (X.floorPart.restr_map h i)).ev (le_refl 2) 0 y (c i k) = (mapBundle 𝒜 (X.floorPart.restr_map h i)).cr (mapTerm 𝒜 (fun y => X.B.a (X.floorPart.val i y)) fun y => X.B.u (X.floorPart.val i y)) (restrCst X.floorPart i b₀ k) y := by
  obtain ⟨L', x', h1, h2⟩ := hb.frames
  obtain ⟨R₀, near⟩ := hb.near
  obtain ⟨c₀, h3, h4⟩ := hb.form
  obtain ⟨L, h5⟩ := exists_cstValues_of_eq (h := h) (𝒰 := X.floorPart) (endSystem_free_eq X) (𝒪.ofEq_heq (endSystem_free_eq X)) L' h1 h2 near hb.smooth hb.off
  exact ⟨fun i => L.part (𝒰 := X.floorPart) i, fun i => ⟨h5 i, cols_of_eq (h := h) (𝒰 := X.floorPart) (endSystem_free_eq X) le_rfl (fun k y hy => (hb.smooth k y hy).1) h3 (h4 i)⟩⟩

variable {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u} {p : ∀ i, (X.floorPart.surf i).S}
  {𝒱 : DomainVar X.Srf.j {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} X.𝓕.DefPar} {hs : 𝒱.IsDivided X.floorPart} {pF : ∀ i, (X.floorPart.sys i).Γ → Prop} [∀ i, DecidablePred (pF i)]

attribute [local instance] fintypeFreeX

/-- **The coordinates of the constants at the interface.** `ζK k z = ζ` if the constant loop of the pair `z` is `(ζ, 0)`. This condition does not use the floors. -/
def IsIfaceCoord {S : Fin M → SmLoop (SumV (GWMemoir.StdE (n - 1)))} [∀ j, FiniteDimensional ℝ (kerLoops (sumCS (stdCS (n - 1))) (S j).1)] (e : Fin M ≃ Pr X.B) (ζK : Csts (fun _ => sumCS (stdCS (n - 1))) S ≃L[ℝ] (IfacePair X.B → ℝ × ℝ)) : Prop :=
  ∀ k j z, e j = .inl z → ∀ t : AddCircle (1 : ℝ), (k j).1 t = (SFT.Fredholm.sumE (GWMemoir.StdE (n - 1))).symm (⟨(ζK k z).1, (ζK k z).2⟩, 0)

set_option maxHeartbeats 800000 in
/-- On each floor `ζK` is `(b, λ A)`, for the constants `(b, λ)` of the punctures of this floor. -/
theorem IsIfaceCoord.eq_cstRead {S₀ : Fin M → SmLoop (GWMemoir.StdE (n - 1))} [∀ j, FiniteDimensional ℝ (kerLoops (sumCS (stdCS (n - 1))) (sumSmLoop (S₀ j)).1)] {e : Fin M ≃ Pr X.B} {ζK : Csts (fun _ => sumCS (stdCS (n - 1))) (fun j => sumSmLoop (S₀ j)) ≃L[ℝ] (IfacePair X.B → ℝ × ℝ)}
    (hζ : IsIfaceCoord e ζK) (ho : HasOrbitEnds (endSystem δ X.hB) J X.B.a X.B.u) (i : Bool) {pF : (X.floorPart.sys i).Γ → Prop} {x : Fin M → (X.floorPart.sys i).Γ} (hx : Injective x) (hp : ∀ y, pF y ↔ ∃ j, x j = y) (hxe : ∀ j, X.floorPart.val i (x j).1 = (nbΓ e (!i) j).1)
    (h0 : ∀ j, (0 : ℝ) ∉ SFT.specSet (SFT.Fredholm.asymOp (stdCS (n - 1)) (S₀ j).1)) (k) (z : IfacePair X.B) (y : {y // pF y}) (hy : X.floorPart.val i y.1.1 = X.ifaceEnd i z) :
    ζK k z = ((cstRead (p := pF) (J₀ := fun _ => stdCS (n - 1)) (S := S₀) (X.floorPart.restr_ends ho i) (X.floorPart.choice D₀ i) hx hp h0 k y).1,
      (cstRead (p := pF) (J₀ := fun _ => stdCS (n - 1)) (S := S₀) (X.floorPart.restr_ends ho i) (X.floorPart.choice D₀ i) hx hp h0 k y).2 * (X.floorPart.choice D₀ i y.1).A) := by
  obtain ⟨y, hy'⟩ := y
  obtain ⟨j, rfl⟩ := (hp y).1 hy'
  have h1 : e j = .inl z := by
    have h2 : pairPt (e j, !!i) = pairPt ((Sum.inl z : Pr X.B), i) := (hxe j).symm.trans (hy.trans (by cases i <;> rfl))
    exact congrArg Prod.fst (pairPt_injective X.hB h2)
  have h3 := (hζ k j z h1 0).symm.trans (cstRead_spec (p := pF) (J₀ := fun _ => stdCS (n - 1)) (S := S₀) (X.floorPart.restr_ends ho i) (X.floorPart.choice D₀ i) hx hp h0 k j 0)
  have h4 := congrArg Prod.fst ((SFT.Fredholm.sumE (GWMemoir.StdE (n - 1))).symm.injective h3)
  exact Prod.ext (congrArg Complex.re h4) (congrArg Complex.im h4)

set_option maxHeartbeats 800000 in
include D₀ in
/-- **Such coordinates exist, and the orientation of the constants is the complex one in them.** -/
theorem exists_ifaceCoord [IsEmpty (FloorNode X.B)] {𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u} {S : Fin M → SmLoop (SumV (GWMemoir.StdE (n - 1)))} [∀ j, FiniteDimensional ℝ (kerLoops (sumCS (stdCS (n - 1))) (S j).1)] {e : Fin M ≃ Pr X.B}
    {x : ∀ i, Fin M → (X.floorPart.sys i).Γ} (hx : ∀ i, Injective (x i)) (hp : ∀ i y, pF i y ↔ ∃ j, x i j = y) (hxe : ∀ i j, X.floorPart.val i (x i j).1 = (nbΓ e (!i) j).1)
    {S₀ : Fin M → SmLoop (GWMemoir.StdE (n - 1))} (hS : S = fun j => sumSmLoop (S₀ j)) (h0 : ∀ j, (0 : ℝ) ∉ SFT.specSet (SFT.Fredholm.asymOp (stdCS (n - 1)) (S₀ j).1)) :
    ∃ ζK : Csts (fun _ => sumCS (stdCS (n - 1))) S ≃L[ℝ] (IfacePair X.B → ℝ × ℝ), IsIfaceCoord e ζK ∧ conjOr ζK (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv ζK) (cstsOr hS h0) = vcx (rotK_sq (IfacePair X.B)) := by
  subst hS
  let ei : IfacePair X.B ≃ Fin M := (Equiv.sumEmpty (IfacePair X.B) (FloorNode X.B)).symm.trans e.symm
  have he : ∀ z, e (ei z) = .inl z := fun z => e.apply_symm_apply _
  have hz : ∀ i z, X.floorPart.val i (x i (ei z)).1 = pairPt ((Sum.inl z : Pr X.B), i) := fun i z => (hxe i _).trans (by
    change pairPt (e (ei z), !!i) = _
    rw [he, Bool.not_not])
  obtain ⟨ζK, h1, -, h2⟩ := ChartData.exists_ifaceCsts (𝒪 := 𝒪) (D₀ := D₀) (pF := pF) (x := x) hx hp h0 ei (fun z => hz true z) (fun z => hz false z)
  refine ⟨ζK, fun k j z hj t => ?_, h2⟩
  obtain rfl : j = ei z := e.injective (hj.trans (he z).symm)
  have h3 := h1 k z ⟨x true (ei z), (hp true _).2 ⟨_, rfl⟩⟩ (hz true z)
  have h4 := cstRead_spec (p := pF true) (J₀ := fun _ => stdCS (n - 1)) (S := S₀) (X.floorPart.orbits 𝒪 true).hasOrbitEnds (X.floorPart.choice D₀ true) (hx true) (hp true) h0 k (ei z) t
  rw [h4, h3]

set_option maxHeartbeats 3200000 in
-- the statement contains the spaces of sections and forms of both floors with all their instances
/-- **The two floors with the constants `b₀` of the centre.** `T i` are coordinates as in `exists_partCsts`, for the loops `S` of the frames of the necks. In them `(v, k)` stands for the section `v + b₀ k` on both floors, with the same `b₀` which is used at the centre of the chart. `ζK` are the coordinates of the constants at the interface, the same for both floors. -/
theorem IsCentreCsts.exists_partCsts [IsEmpty (FloorNode X.B)] [∀ i, Unique {k // X.isUpper k = i}] {𝒪 : OrbitData (endSystem δ X.hB).free J X.B.a X.B.u} {S : Fin M → SmLoop (SumV (GWMemoir.StdE (n - 1)))} [∀ j, FiniteDimensional ℝ (kerLoops (sumCS (stdCS (n - 1))) (S j).1)]
    {Θ : Bool → Fin M → (mapBundle 𝒜 h.free).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 X.B.a X.B.u)} {x : ∀ i, Fin M → (X.floorPart.sys i).Γ} {b₀ : X.Srf.S → Csts (fun _ => sumCS (stdCS (n - 1))) S →ₗ[ℝ] ℝ × (Fin X.N → ℝ)}
    {c : ∀ i, Csts (fun _ => sumCS (stdCS (n - 1))) S →L[ℝ] PartForm 𝒜 h i} (hb : IsCentreCsts 𝒪 Θ x b₀ c) {e : Fin M ≃ Pr X.B} (hx : ∀ i, Injective (x i)) (hp : ∀ i y, pF i y ↔ ∃ j, x i j = y) (hxe : ∀ i j, X.floorPart.val i (x i j).1 = (nbΓ e (!i) j).1)
    {S₀ : Fin M → SmLoop (GWMemoir.StdE (n - 1))} (hS : S = fun j => sumSmLoop (S₀ j)) (h0 : ∀ j, (0 : ℝ) ∉ SFT.specSet (SFT.Fredholm.asymOp (stdCS (n - 1)) (S₀ j).1))
    {X₁ : Bool → Type} [∀ i, NormedAddCommGroup (X₁ i)] [∀ i, NormedSpace ℝ (X₁ i)] [∀ i, CompleteSpace (X₁ i)] (cc : ∀ i, ConstraintCut (partConV 𝒜 h D₀ 𝒱 i) (X₁ i)) (τ : ∀ i, Or (Orientation.zK ({k // X.isUpper k = i} → ℝ)))
    [∀ i, DecidableEq (X.floorPart.sys i).Γ] {d : WeightSelector J} {𝔉 : OrbitFrames d 2} (hU : ∀ i, (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) i).Uses 𝔉 0) {l : ∀ i, List (X.floorPart.sys i).Γ} (hl : ∀ i, (l i).Nodup) (hl' : ∀ i y, y ∈ l i) :
    ∃ (T : ∀ i, (PartSec 𝒜 h i × ({y // pF i y} → ℝ × ℝ)) ≃L[ℝ] (PartSec 𝒜 h i × Csts (fun _ => sumCS (stdCS (n - 1))) S)) (ζK : Csts (fun _ => sumCS (stdCS (n - 1))) S ≃L[ℝ] (IfacePair X.B → ℝ × ℝ)),
      IsIfaceCoord e ζK ∧ (∀ i v, (T i).symm (v, 0) = (v, 0)) ∧
      (∀ i v, Reps 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) ((X.floorPart.choice D₀ i).fields 𝒜 (X.floorPart.restr_map h i)) (le_refl 2) ((endSplit (pF i)).symm (0, ((T i).symm v).2), ((T i).symm v).1)
        fun z => sev (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) (Nat.le_succ 2) 0 z v.1 + b₀ (X.floorPart.val i z) v.2) ∧
      (∀ v z (y : {y // pF true y}), X.floorPart.val true y.1.1 = z.1.2 → ζK v.2 z = ((((T true).symm v).2 y).1, (((T true).symm v).2 y).2 * (X.floorPart.choice D₀ true y.1).A)) ∧
      (∀ v z (y : {y // pF false y}), X.floorPart.val false y.1.1 = z.1.1 → ζK v.2 z = ((((T false).symm v).2 y).1, (((T false).symm v).2 y).2 * (X.floorPart.choice D₀ false y.1).A)) ∧
      conjOr ζK (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv ζK) (cstsOr hS h0) = vcx (rotK_sq (IfacePair X.B)) ∧
      ∀ i, (∀ v, (floorExt 𝒜 (X.floorPart.restr_map h i) (X.floorPart.restr_ends (𝒪.ofEq (endSystem_free_eq X)).hasOrbitEnds i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (pF i)).1 ((T i).symm v) =
          (rowOp (c i) (floorSec 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) i).hasOrbitEnds (le_refl 2) 0)).1 v) ∧
        ∃ (e : IsExt (floorSec 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) i).hasOrbitEnds (le_refl 2) 0) (rowOp (c i) (floorSec 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) i).hasOrbitEnds (le_refl 2) 0)))
          (s : ShiftSplit ((floorCut 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (pF i) (X.partCon 𝒜 i) (T i) (cc i)).op (endVar 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) i).hasOrbitEnds (X.floorPart.choice D₀ i) (le_refl 2) 0 (pF i) (partVar p hs i) (pts_part X.floorPart pts_subset_markedB i))
            (rowOp (c i) (floorSec 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) i).hasOrbitEnds (le_refl 2) 0))) ℝ (PartKer D₀ 𝒱 i (cc i)))
          (k : ∀ y, s.op.1 (ContinuousLinearEquiv.refl ℝ _ y) = ContinuousLinearEquiv.refl ℝ _ ((partSplit (𝒪.ofEq (endSystem_free_eq X)).hasOrbitEnds p hs i (cc i)).op.1 y)),
          (∀ x, s.toE x = (((partSplit (𝒪.ofEq (endSystem_free_eq X)).hasOrbitEnds p hs i (cc i)).toE x).1 default, ((partSplit (𝒪.ofEq (endSystem_free_eq X)).hasOrbitEnds p hs i (cc i)).toE x).2)) ∧
          conjOr (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _) k (floorSurfOr 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (partVar p hs i) (X.partCon 𝒜 i) (pts_part X.floorPart pts_subset_markedB i) ((X.pointCon 𝒜).isTransversal_restr 𝒜 h X.floorPart X.mem_floorPart (X.pointCon_isTransversal 𝒜 h) i) (cc i) (τ i) (hU i) (hl i) (hl' i)) =
            levelOr s (conjOr (ContinuousLinearEquiv.funUnique {k // X.isUpper k = i} ℝ ℝ) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (τ i))
              (constrOr _ (endVar 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) i).hasOrbitEnds (X.floorPart.choice D₀ i) (le_refl 2) 0 (pF i) (partVar p hs i) (pts_part X.floorPart pts_subset_markedB i)) (sumK (vcx (partVar p hs i).rot_rot) (vcx (partRot_sq (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) i).hasOrbitEnds (X.floorPart.choice D₀ i) fun x => ¬pF i x)))
                ((X.partCon 𝒜 i).conOr ((X.pointCon 𝒜).isTransversal_restr 𝒜 h X.floorPart X.mem_floorPart (X.pointCon_isTransversal 𝒜 h) i))
                (extOr e (mapOr 𝒜 (X.floorPart.restr_map h i) (le_refl 2) (hU i) (hl i) (hl' i)) (cstsOr hS h0))) := by
  subst hS
  have : ∀ j, CompleteSpace (kerLoops (sumCS (stdCS (n - 1))) (sumSmLoop (S₀ j)).1) := fun j => FiniteDimensional.complete ℝ _
  have hv := hb.values
  let L := hv.choose
  have hL := hv.choose_spec
  have key := fun i => ChartData.exists_partCsts (𝒜 := 𝒜) (h := h) (D₀ := D₀) (p := p) (𝒱 := 𝒱) (hs := hs) (pF := pF) (x := x) hx hp h0 i (hL i).1 (hL i).2 (cc i) (τ i) (hU i) (hl i) (hl' i)
  have ho := (𝒪.ofEq (endSystem_free_eq X)).hasOrbitEnds
  have hK := exists_ifaceCoord (𝒪 := 𝒪.ofEq (endSystem_free_eq X)) (D₀ := D₀) (pF := pF) (e := e) hx hp hxe rfl h0
  refine ⟨fun i => (key i).choose_spec.choose, hK.choose, hK.choose_spec.1, fun i => (key i).choose_spec.choose_spec.1, fun i => (key i).choose_spec.choose_spec.2.2.1, fun v z y hy => ?_, fun v z y hy => ?_, hK.choose_spec.2,
    fun i => ⟨(key i).choose_spec.choose_spec.2.2.2.1, (key i).choose, (key i).choose_spec.choose_spec.2.2.2.2⟩⟩
  · rw [(key true).choose_spec.choose_spec.2.1 v]
    exact hK.choose_spec.1.eq_cstRead ho true (hx true) (hp true) (hxe true) h0 v.2 z y hy
  · rw [(key false).choose_spec.choose_spec.2.1 v]
    exact hK.choose_spec.1.eq_cstRead ho false (hx false) (hp false) (hxe false) h0 v.2 z y hy

end SFT.ChartData

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["exists_partCsts", "exists_isCentreCsts", "IsCentreCsts", "eq_cstRead", "exists_ifaceCoord", "exists_cstValues_of_eq", "cols_of_eq"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
