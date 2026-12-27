import SFT.Building.InterleaveStrandColumn
import SFT.Building.InterleaveStrandCover

/-!
# Interleaving: the columns, the interface pairs and the free punctures

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4 and 12.3; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Chapter 9.

Maps on the glued surfaces over the building `B` are put together from the maps of the sequences over the parts `W_c` and from trivial cylinders over the columns `U_s` (`InterleaveData.IsRead`).

* **`InterleaveData.exists_columns`**: the parametrizations of the orbits and the heights of the cylinders over `U_s` can be chosen such that the maps converge over `U_s` to the map of the limit: on the cylinders, at the interface pairs and at the free punctures.
* **`InterleaveData.exists_ifaces_free`**: with this choice the maps have, at all interface pairs and all free punctures of `B`, coordinates which converge to those of the limit.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-- The reading in another coordinate of the same cylinder. -/
theorem FamConv.ReadsOn.change {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P₀ F₀ : Set (NodedSurface.sigma Y).S} {N : ℕ} {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} {P : orbits H}
    {γ : EmbeddedLoop E Q} {𝓕 : BuildingFamily B P₀ F₀} {β : ℝ → ℝ} {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ} {q p : (NodedSurface.sigma Y).S} (C : FamConv 𝓕 L β v₀ l αs) {φ φ' ψ ψ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ} {c d₁ d₂ c' e₁ e₂ : ℝ × ℝ}
    (F : IsCylForm 𝓕.𝔅 L v₀ P γ q p φ φ' c d₁ d₂) (F' : IsCylForm 𝓕.𝔅 L v₀ P γ q p ψ ψ' c' e₁ e₂) {i : ι} {a : (C.srf i).S → ℝ} {u : (C.srf i).S → Q} {e : ℝ × ℝ} (h : C.ReadsOn P γ φ i a u (c + e)) : C.ReadsOn P γ ψ i a u (c' + e) := by
  obtain ⟨μ, hμ, h1⟩ := IsCylCoord.exists_smul F.coord F'.coord
  obtain ⟨ν, rfl⟩ := GWMemoir.General.exists_expPolar hμ
  have h2 : ∀ r, (NodedSurface.sigma Y).polar ψ r = (NodedSurface.sigma Y).polar φ (ν + r) := fun r => by rw [polar, h1, ← expPolar_add_eq]; rfl
  have h3 := (F'.map 0).symm.trans ((congrArg _ (h2 0)).trans (F.map _))
  rw [stdEnd_add] at h3
  have h4 := congrArg Prod.fst h3
  obtain ⟨j, h5⟩ := FamConv.loopR_inj (congrArg Prod.snd h3)
  have h4' : c'.1 = c.1 + P.1.T * ν.1 := by simpa [stdEnd] using h4
  have h5' : c'.2 = c.2 + (P.1.k : ℤ) * ν.2 + j := by simpa [stdEnd] using h5
  intro r hr
  rw [h2] at hr ⊢
  rw [h _ hr, stdEnd_add, Prod.fst_add, Prod.snd_add, Prod.fst_add, Prod.snd_add, h4', h5',
    show c.2 + (P.1.k : ℤ) * ν.2 + (j : ℝ) + e.2 = c.2 + e.2 + (P.1.k : ℤ) * ν.2 + j by ring, stdEnd_int, add_right_comm]

namespace InterleaveData

variable {K S : Type} [Finite K] {𝒰 : Ultrafilter ℕ} {z : K → ℕ → Building H 3 (δ.δ 0).δ} {col : S → orbits H} {β : ℝ → ℝ} {hβ : IsCutoff β}
  (D : InterleaveData 𝒰 z col hβ) {βs : ℕ → Building H 3 (δ.δ 0).δ} (C₀ : FamConv D.𝓕 D.L β D.v₀ (𝒰 : Filter ℕ) βs)

/-- The base loops at the punctures over the orbit of a column. -/
lemma exists_loop (s : S) : ∃ g ∈ (col s).1.reps, ∀ x, D.B.orbit x = some (col s) → D.L.γ x = g.1 := by
  obtain ⟨q₀, -, -, h1, -⟩ := D.placed.col_neg s
  obtain ⟨g, hg, e⟩ := D.L.mem _ _ h1
  exact ⟨g, hg, fun x hx => by rw [← e]; exact D.hL x _ (hx.trans h1.symm) (by rw [hx]; rfl)⟩

/-- All cylinders of a column lie over its orbit. -/
lemma orbit_column (s : S) : ∀ (m : ℕ) {q p : (NodedSurface.sigma D.Y).S}, D.B.IsCylPair q p → q ∈ D.U s → D.B.floor q = m → D.B.orbit p = some (col s) := by
  obtain ⟨q₀, -, -, h1, h2⟩ := D.placed.col_neg s
  have hW := D.placed.col_range s
  intro m
  induction m with
  | zero =>
    intro q p hp hq hm
    rw [hp.orbit_eq D.hB, h2 q hq hp.1 hm, h1]
  | succ m ih =>
    intro q p hp hq hm
    obtain ⟨p', hp', hi⟩ : ∃ p' ∈ D.U s, D.B.IsIface p' q := by
      by_contra hcon
      push Not at hcon
      have := hW.neg q hq hp.1 fun w hw hwW => hcon w hwW hw
      omega
    obtain ⟨q', hq'⟩ := BuildingData.exists_cylPair_left D.hB (.inr ⟨_, hi⟩) (D.placed.col_trivial s p' hp')
    have hf := hi.2
    have hf' := hq'.floor_eq D.hB
    rw [hp.orbit_eq D.hB, ← D.hB.orbit_iface _ _ hi]
    exact ih hq' (hW.mem_component D.hB hp' (by rw [← connectedComponent_eq hq'.2.2.1]; exact mem_connectedComponent)) (by omega)

variable {D C₀}

/-- **The coordinate of a cylinder at the parameter `i`** and the coordinate of the limit differ by a translation. -/
lemma exists_translation {s : S} {i : ℕ} (hfix : ∀ c y, (⟨c, y⟩ : (NodedSurface.sigma D.Y).S) ∈ cylSet D.B → ((D.𝓕.S.G c).𝔡.j (D.𝓕.parO (C₀.pp i) c).1.2).J y = (D.Y c).j.J y)
    (T : ColumnData D.B (D.U s) D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i)) {j : ℕ} (hj : j ≤ D.B.top) {φ φ' : OpenPartialHomeomorph (NodedSurface.sigma D.Y).S ℂ} (hc : (NodedSurface.sigma D.Y).IsCylCoord (T.p j) (T.q j) φ φ') :
    ∃ ν : ℝ × ℝ, ∀ r, ∃ w, T.m j * w = expPolar (r + ν) ∧ (T.φ' j).symm w = (NodedSurface.sigma D.Y).polar φ r := by
  have htr : ∀ x ∈ connectedComponent (T.q j), x ∈ cylSet D.B := fun x hx => (BuildingData.isTrivialCyl_congr (connectedComponent_eq hx)).1 (T.pair j hj).2.2.2
  have hp := connectedComponent_eq (T.p_mem hj)
  have : Nonempty (NodedSurface.sigma D.Y).S := ⟨T.p j⟩
  have h1 : (MultiDisks.withK (D.str C₀ i)).IsCylCoord (T.p j) (T.q j) φ φ' :=
    { pos := MultiDisks.isHolChart_withK hc.pos fun x hx => hfix x.1 x.2 (htr x (by rw [hc.source, ← hp] at hx; exact hx.1))
      neg := MultiDisks.isHolChart_withK hc.neg fun x hx => hfix x.1 x.2 (htr x (by rw [hc.symm.source] at hx; exact hx.1))
      target := hc.target
      target' := hc.target'
      source := hc.source
      inv := hc.inv }
  obtain ⟨μ, hμ, h2⟩ := IsCylCoord.exists_smul (T.coord j hj).symm h1
  obtain ⟨ν, hν⟩ := GWMemoir.General.exists_expPolar (mul_ne_zero (T.m_ne j) hμ)
  refine ⟨ν, fun r => ⟨μ * expPolar r, ?_, (h2 _).symm⟩⟩
  rw [expPolar_add_eq, hν]; ring

/-- The maps over a column are trivial cylinders in the coordinate of the limit. -/
lemma reads_of_formula {s : S} {i : ℕ} {T : ColumnData D.B (D.U s) D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i)} {j : ℕ} {φ φ' : OpenPartialHomeomorph (NodedSurface.sigma D.Y).S ℂ} {ν : ℝ × ℝ}
    (hν : ∀ r, ∃ w, T.m j * w = expPolar (r + ν) ∧ (T.φ' j).symm w = (NodedSurface.sigma D.Y).polar φ r) {g : EmbeddedLoop E Q} {q p : (NodedSurface.sigma D.Y).S} {c d₁ d₂ : ℝ × ℝ} (F : IsCylForm D.𝓕.𝔅 D.L D.v₀ (col s) g q p φ φ' c d₁ d₂) (t τ : ℝ)
    {a : (C₀.srf i).S → ℝ} {u : (C₀.srf i).S → Q}
    (h : ∀ (w : ℂ) (p : ℝ × ℝ), T.m j * w = expPolar p → (T.φ' j).symm w ∈ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar (C₀.pp i).1) →
      a (D.𝓕.prP (C₀.pp i) ((T.φ' j).symm w)) = (col s).1.T * p.1 + τ ∧ u (D.𝓕.prP (C₀.pp i) ((T.φ' j).symm w)) = coverCurve (loopRot g (t : S1)) (col s).1.k p.2) :
    C₀.ReadsOn (col s) g φ i a u ((col s).1.T * ν.1 + τ - gluedShift (C₀.r i) (flo D.hB p), (col s).1.k * ν.2 + t) := fun r hr => by
  obtain ⟨w, h1, h2⟩ := hν r
  rw [← h2] at hr
  obtain ⟨h3, h4⟩ := h w _ h1 hr
  rw [h2] at h3 h4
  unfold FamConv.rdH
  rw [h3, h4, F.floor_eq]
  refine Prod.ext (by simp only [stdEnd, Prod.fst_add]; ring) ?_
  change D.L.emb (g.1 ((((col s).1.k * (r.2 + ν.2) : ℝ) : S1) + (t : S1))) = D.L.emb (g.1 (((((col s).1.k : ℕ) : ℤ) * r.2 + ((col s).1.k * ν.2 + t) : ℝ) : S1))
  rw [← AddCircle.coe_add]
  refine congrArg (fun x : ℝ => D.L.emb (g.1 (x : S1))) ?_
  push_cast; ring

variable (D C₀)

/-- **The maps over the columns.** The parametrizations of the orbits and the heights can be chosen such that the maps converge over the columns to the map of the limit: on the cylinders, at the interface pairs and at the free punctures. -/
theorem exists_columns : ∃ (γ : ∀ (s : S) (i : ℕ), ColumnData D.B (D.U s) D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i) → EmbeddedLoop E Q) (τ : ∀ (s : S) (i : ℕ), ColumnData D.B (D.U s) D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i) → ℝ),
    (∀ s i T, γ s i T ∈ (col s).1.reps) ∧ ∀ (a₂ : ∀ i, (C₀.srf i).S → ℝ) (u₂ : ∀ i, (C₀.srf i).S → Q), D.IsRead C₀ γ τ a₂ u₂ → ∀ s,
      (∀ q p, D.B.IsCylPair q p → q ∈ D.U s → CylReads δ D.N D.B (𝒰 : Filter ℕ) (fun i => C₀.rdH i (C₀.r i) (a₂ i) (u₂ i)) (mapOf δ D.𝓕.𝔅 D.L D.hB D.v₀) p q) ∧
      (∀ z : IfacePair D.B, z.1.1 ∈ D.U s → C₀.HasIface a₂ u₂ z) ∧ ∀ y : FreePunct D.B, y.1 ∈ D.U s → C₀.HasFree a₂ u₂ y := by
  classical
  choose g hg hgL using D.exists_loop
  choose q₀ q1 q2 q3 q4 using D.placed.col_neg
  have hp₀ : ∀ s, ∃ p, D.B.IsCylPair (q₀ s) p := fun s => BuildingData.exists_cylPair_right D.hB (.inl (q2 s)) (D.placed.col_trivial s _ (q1 s))
  choose p₀ hp₀ using hp₀
  have hform : ∀ s {q p : (NodedSurface.sigma D.Y).S}, D.B.IsCylPair q p → q ∈ D.U s → ∃ φ φ' c d₁ d₂, IsCylForm D.𝓕.𝔅 D.L D.v₀ (col s) (g s) q p φ φ' c d₁ d₂ := fun s q p hp hq =>
    exists_isCylForm D.center (hg s) hp (D.orbit_column s _ hp hq rfl) (D.discs q p hp)
  choose φ₀ φ₀' c₀ d₁₀ d₂₀ F₀ using fun s => hform s (hp₀ s) (q1 s)
  have hneg : ∀ s i (T : ColumnData D.B (D.U s) D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i)), T.q 0 = q₀ s ∧ T.p 0 = p₀ s := fun s i T => by
    have h1 := T.pair 0 (Nat.zero_le _)
    have h2 := q4 s _ (T.mem 0 (Nat.zero_le _)) h1.1 (T.floor 0 (Nat.zero_le _))
    exact ⟨h2, BuildingData.IsCylPair.unique_right D.hB h1 (h2 ▸ hp₀ s)⟩
  -- the choice of the constants: on the lowest floor the maps are the map of the limit
  have hch : ∀ s i (T : ColumnData D.B (D.U s) D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i)), ∃ (γ' : EmbeddedLoop E Q) (τ : ℝ), γ' ∈ (col s).1.reps ∧
      ((∀ c y, (⟨c, y⟩ : (NodedSurface.sigma D.Y).S) ∈ cylSet D.B → ((D.𝓕.S.G c).𝔡.j (D.𝓕.parO (C₀.pp i) c).1.2).J y = (D.Y c).j.J y) → ∀ (a : (C₀.srf i).S → ℝ) (u : (C₀.srf i).S → Q),
        (∀ (w : ℂ) (p : ℝ × ℝ), T.m 0 * w = expPolar p → (T.φ' 0).symm w ∈ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar (C₀.pp i).1) →
          a (D.𝓕.prP (C₀.pp i) ((T.φ' 0).symm w)) = (col s).1.T * p.1 + τ ∧ u (D.𝓕.prP (C₀.pp i) ((T.φ' 0).symm w)) = coverCurve γ' (col s).1.k p.2) → C₀.ReadsOn (col s) (g s) (φ₀ s) i a u (c₀ s)) := fun s i T => by
    by_cases hfix : ∀ c y, (⟨c, y⟩ : (NodedSurface.sigma D.Y).S) ∈ cylSet D.B → ((D.𝓕.S.G c).𝔡.j (D.𝓕.parO (C₀.pp i) c).1.2).J y = (D.Y c).j.J y
    · obtain ⟨ν, hν⟩ := exists_translation hfix T (Nat.zero_le _) (φ := φ₀ s) (φ' := φ₀' s) (by rw [(hneg s i T).1, (hneg s i T).2]; exact (F₀ s).coord)
      refine ⟨loopRot (g s) (((c₀ s).2 - (col s).1.k * ν.2 : ℝ) : S1), (c₀ s).1 - (col s).1.T * ν.1 + gluedShift (C₀.r i) (flo D.hB (p₀ s)), ((col s).1.mem_reps_iff (hg s)).2 ⟨_, fun t => rfl⟩, fun _ a u h => ?_⟩
      have h1 := reads_of_formula hν (F₀ s) _ _ h
      rwa [show ((col s).1.T * ν.1 + ((c₀ s).1 - (col s).1.T * ν.1 + gluedShift (C₀.r i) (flo D.hB (p₀ s))) - gluedShift (C₀.r i) (flo D.hB (p₀ s)), (col s).1.k * ν.2 + ((c₀ s).2 - (col s).1.k * ν.2)) = c₀ s from Prod.ext (by ring) (by ring)] at h1
    · exact ⟨g s, 0, hg s, fun h => absurd h hfix⟩
  choose γ τ hγ hγ' using hch
  refine ⟨γ, τ, hγ, fun a₂ u₂ h s => ?_⟩
  have hW := D.placed.col_range s
  have hs : C₀.StrFix (cylSet D.B) := D.nat.strFix D.one C₀
  have hpos := h.rr_pos
  -- on every cylinder the maps are trivial cylinders
  have hex : ∀ {q p : (NodedSurface.sigma D.Y).S} {φ φ' : OpenPartialHomeomorph (NodedSurface.sigma D.Y).S ℂ} {c d₁ d₂ : ℝ × ℝ}, q ∈ D.U s → IsCylForm D.𝓕.𝔅 D.L D.v₀ (col s) (g s) q p φ φ' c d₁ d₂ →
      ∀ᶠ i in (𝒰 : Filter ℕ), ∃ e, C₀.ReadsOn (col s) (g s) φ i (a₂ i) (u₂ i) e := fun {q p φ φ' c d₁ d₂} hq F => by
    filter_upwards [h.column s, hs] with i ⟨T, _, _, _, h1⟩ hfix
    obtain ⟨j, hj, rfl, rfl⟩ := T.exists_eq_of_pair D.hB F.pair hq
    obtain ⟨ν, hν⟩ := exists_translation hfix T hj F.coord
    obtain ⟨θ, hθ⟩ := exists_loopRot (hg s) (hγ s i T)
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    exact ⟨_, reads_of_formula hν F t (τ s i T) (by have h2 := h1 j hj; rw [hθ] at h2; exact h2)⟩
  have key : ∀ (m : ℕ) {q p : (NodedSurface.sigma D.Y).S} {φ φ' : OpenPartialHomeomorph (NodedSurface.sigma D.Y).S ℂ} {c d₁ d₂ : ℝ × ℝ}, q ∈ D.U s → D.B.floor q = m → IsCylForm D.𝓕.𝔅 D.L D.v₀ (col s) (g s) q p φ φ' c d₁ d₂ →
      ∃ e : ℕ → ℝ × ℝ, Tendsto e 𝒰 (𝓝 0) ∧ ∀ᶠ i in (𝒰 : Filter ℕ), C₀.ReadsOn (col s) (g s) φ i (a₂ i) (u₂ i) (c + e i) := by
    intro m
    induction m with
    | zero =>
      intro q p φ φ' c d₁ d₂ hq hm F
      obtain rfl := q4 s q hq F.pair.1 hm
      obtain rfl := BuildingData.IsCylPair.unique_right D.hB F.pair (hp₀ s)
      refine ⟨fun _ => 0, tendsto_const_nhds, ?_⟩
      filter_upwards [h.column s, hs] with i ⟨T, _, _, _, h1⟩ hfix
      exact FamConv.ReadsOn.change C₀ (F₀ s) F (by rw [add_zero]; exact hγ' s i T hfix _ _ (h1 0 (Nat.zero_le _)))
    | succ m ih =>
      intro q p φ φ' c d₁ d₂ hq hm F
      obtain ⟨p', hp', hi⟩ : ∃ p' ∈ D.U s, D.B.IsIface p' q := by
        by_contra hcon
        push Not at hcon
        have := hW.neg q hq F.pair.1 fun w hw hwW => hcon w hwW hw
        omega
      obtain ⟨q', hq'⟩ := BuildingData.exists_cylPair_left D.hB (.inr ⟨_, hi⟩) (D.placed.col_trivial s p' hp')
      have hf := hi.2
      have hf' := hq'.floor_eq D.hB
      have hqU : q' ∈ D.U s := hW.mem_component D.hB hp' (by rw [← connectedComponent_eq hq'.2.2.1]; exact mem_connectedComponent)
      obtain ⟨φ₁, φ₁', c₁, e₁, e₂, F₁⟩ := hform s hq' hqU
      obtain ⟨e₀, k1, k2⟩ := ih hqU (by omega) F₁
      exact C₀.readsOn_step ⟨(p', q), hi⟩ (hgL s _ F₁.orbit) F₁ F rfl rfl (hpos.mono fun i h => h _) k1 k2 (hex hq F)
  refine ⟨fun q p hp hq => ?_, fun z hz => ?_, fun y hy => ?_⟩
  · obtain ⟨φ, φ', c, d₁, d₂, F⟩ := hform s hp hq
    obtain ⟨e, k1, k2⟩ := key _ hq rfl F
    exact C₀.cylReads_of_readsOn F k1 k2
  · obtain ⟨q', hq'⟩ := BuildingData.exists_cylPair_left D.hB (.inr ⟨_, z.2⟩) (D.placed.col_trivial s _ hz)
    have hqU : q' ∈ D.U s := hW.mem_component D.hB hz (by rw [← connectedComponent_eq hq'.2.2.1]; exact mem_connectedComponent)
    have hz' : z.1.2 ∈ D.U s := by
      by_contra hcon
      have h1 := hW.pos _ hz (.inr ⟨_, z.2⟩) fun w hw hwW => hcon (z.2.eq_right hw ▸ hwW)
      have h2 := D.hB.floor_le z.1.2
      have h3 := z.2.2
      omega
    obtain ⟨p, hp⟩ := BuildingData.exists_cylPair_right D.hB (.inr ⟨_, z.2⟩) (D.placed.col_trivial s _ hz')
    obtain ⟨φ, φ', c, d₁, d₂, F⟩ := hform s hq' hqU
    obtain ⟨φ₁, φ₁', c₁, e₁, e₂, F₁⟩ := hform s hp hz'
    obtain ⟨e, k1, k2⟩ := key _ hqU rfl F
    exact C₀.hasIface_of_readsOn hβ z (hgL s _ F.orbit) F F₁ rfl rfl (hpos.mono fun i h => h _) k1 k2
  · have ht := D.placed.col_trivial s _ hy
    rcases y.2 with h1 | h1
    · obtain ⟨p, hp⟩ := BuildingData.exists_cylPair_right D.hB (.inl h1) ht
      obtain ⟨φ, φ', c, d₁, d₂, F⟩ := hform s hp hy
      obtain ⟨e, k1, k2⟩ := key _ hy rfl F
      exact C₀.hasFree_of_readsOn F y false rfl (iff_of_false (fun h2 => disjoint_left.1 D.hB.neg_pos h1 h2) (by simp)) (hgL s _ F.orbit') k1 k2
    · obtain ⟨q, hq⟩ := BuildingData.exists_cylPair_left D.hB (.inl h1) ht
      have hqU : q ∈ D.U s := hW.mem_component D.hB hy (by rw [← connectedComponent_eq hq.2.2.1]; exact mem_connectedComponent)
      obtain ⟨φ, φ', c, d₁, d₂, F⟩ := hform s hq hqU
      obtain ⟨e, k1, k2⟩ := key _ hqU rfl F
      exact C₀.hasFree_of_readsOn F y true rfl (iff_of_true h1 rfl) (hgL s _ F.orbit) k1 k2

/-- **The interface pairs and the free punctures of `B`.** The parametrizations of the orbits and the heights of the trivial cylinders over the columns can be chosen such that all maps which are put together with this choice have, at every interface pair and at every free puncture of `B`,
coordinates which converge to those of the limit; and they converge on the cylinders of the columns. -/
theorem exists_ifaces_free : ∃ (γ : ∀ (s : S) (i : ℕ), ColumnData D.B (D.U s) D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i) → EmbeddedLoop E Q) (τ : ∀ (s : S) (i : ℕ), ColumnData D.B (D.U s) D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i) → ℝ),
    (∀ s i T, γ s i T ∈ (col s).1.reps) ∧ ∀ (a₂ : ∀ i, (C₀.srf i).S → ℝ) (u₂ : ∀ i, (C₀.srf i).S → Q), D.IsRead C₀ γ τ a₂ u₂ →
      (∀ s q p, D.B.IsCylPair q p → q ∈ D.U s → CylReads δ D.N D.B (𝒰 : Filter ℕ) (fun i => C₀.rdH i (C₀.r i) (a₂ i) (u₂ i)) (mapOf δ D.𝓕.𝔅 D.L D.hB D.v₀) p q) ∧
      (∀ z : IfacePair D.B, C₀.HasIface a₂ u₂ z) ∧ ∀ y : FreePunct D.B, C₀.HasFree a₂ u₂ y := by
  obtain ⟨γ, τ, h1, h2⟩ := D.exists_columns C₀
  refine ⟨γ, τ, h1, fun a₂ u₂ h => ⟨fun s => (h2 a₂ u₂ h s).1, fun z => ?_, fun y => ?_⟩⟩
  · rcases D.placed.cover z.1.1 with ⟨c, hc⟩ | ⟨s, hs⟩
    exacts [h.hasIface_part c z hc, (h2 a₂ u₂ h s).2.1 z hs]
  · rcases D.placed.cover y.1 with ⟨c, hc⟩ | ⟨s, hs⟩
    exacts [h.hasFree_part c y hc, (h2 a₂ u₂ h s).2.2 y hs]

end InterleaveData

end SFT
