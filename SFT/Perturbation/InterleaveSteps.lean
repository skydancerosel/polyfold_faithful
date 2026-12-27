/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SFT.Perturbation.InterleaveClasses

/-!
# The interleaving of limits: from one floor to all floors

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3 and 18.1; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Chapters 8 and 9.

A building with `t + 2` floors is stacked from its lowest floor and the building of the other floors. The pieces of the two parts are pieces of the building, so the statement for one floor and the statement for `t + 1` floors give limits of the two parts, and stacking is continuous.

* **`PiecesInterleaveOne.interleave`**: the interleaving of limits for buildings with one floor gives `PiecesInterleave δ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-- A bijection onto a sum divides the source. -/
theorem exists_split_equiv {A B C K : Type*} {φ : A ⊕ B → C} (hφ : Bijective φ) (e : K ≃ C) {S : Set K} (hS : S = {c | ∃ b, φ (.inl b) = e c}) :
    (∃ f : S ≃ A, ∀ c, φ (.inl (f c)) = e c.1) ∧ ∃ g : ↥Sᶜ ≃ B, ∀ c, φ (.inr (g c)) = e c.1 := by
  subst hS
  have h1 : ∀ c : ↥{c | ∃ b, φ (.inl b) = e c}ᶜ, ∃ b, φ (.inr b) = e c.1 := fun c => by
    obtain ⟨b | b, hb⟩ := hφ.2 (e c.1)
    · exact (c.2 ⟨b, hb⟩).elim
    · exact ⟨b, hb⟩
  choose f hf using fun c : ↥{c | ∃ b, φ (.inl b) = e c} => c.2
  choose g hg using h1
  refine ⟨⟨Equiv.ofBijective f ⟨fun c c' h => ?_, fun b => ?_⟩, hf⟩, ⟨Equiv.ofBijective g ⟨fun c c' h => ?_, fun b => ?_⟩, hg⟩⟩
  · exact Subtype.ext (e.injective ((hf c).symm.trans (h ▸ hf c')))
  · exact ⟨⟨e.symm (φ (.inl b)), b, (e.apply_symm_apply _).symm⟩, Sum.inl_injective (hφ.1 ((hf _).trans (e.apply_symm_apply _)))⟩
  · exact Subtype.ext (e.injective ((hg c).symm.trans (h ▸ hg c')))
  · refine ⟨⟨e.symm (φ (.inr b)), fun ⟨b', h⟩ => ?_⟩, Sum.inr_injective (hφ.1 ((hg _).trans (e.apply_symm_apply _)))⟩
    exact Sum.inl_ne_inr (hφ.1 (h.trans (e.apply_symm_apply _)))

/-- `α` is holomorphic on its trivial cylinders, has the class `a` and `t + 1` floors, and its pieces have the classes `w_c`. -/
def HasPieces (a : BClass H) (t : ℕ) {K : Type} (w : K → BldSpace δ) (α : Building H 3 (δ.δ 0).δ) : Prop :=
  α.CylHolomorphic ∧ α.cls = a ∧ α.data.top = t ∧ ∃ e : K ≃ α.floorPieces, ∀ c, bldClass (α.piece (e c)) = w c

/-- `p` is a limit of the buildings `α_i` whose pieces are pieces of the `y_c`. -/
def IsInterleaved (𝒰 : Ultrafilter ℕ) (α : ℕ → Building H 3 (δ.δ 0).δ) (a : BClass H) (t : ℕ) {K : Type} (y : K → Building H 3 (δ.δ 0).δ) (p : Building H 3 (δ.δ 0).δ) : Prop :=
  Tendsto (fun i => bldClass (α i)) 𝒰 (𝓝 (bldClass p)) ∧ p.CylHolomorphic ∧ p.cls = a ∧ t ≤ p.data.top ∧ ∀ b : p.floorPieces, ∃ (c : K) (b' : (y c).floorPieces), buildingClass δ (p.piece b) = buildingClass δ ((y c).piece b')

variable (δ) in
/-- The interleaving for buildings with `t + 1` floors, for almost all `i`. -/
def InterleaveAt (𝒰 : Ultrafilter ℕ) (t : ℕ) : Prop :=
  ∀ (a : BClass H) (α : ℕ → Building H 3 (δ.δ 0).δ) (K : Type) [Finite K] (w : ℕ → K → BldSpace δ) (y : K → Building H 3 (δ.δ 0).δ), (∀ᶠ i in (𝒰 : Filter ℕ), HasPieces a t (w i) (α i)) → (∀ c, (y c).CylHolomorphic) →
    (∀ c, Tendsto (fun i => w i c) 𝒰 (𝓝 (bldClass (y c)))) → ∃ p, IsInterleaved 𝒰 α a t y p

/-- It is enough to consider sequences for which all members have the property. -/
theorem interleaveAt_of_forall {𝒰 : Ultrafilter ℕ} {t : ℕ} (h : ∀ (a : BClass H) (α : ℕ → Building H 3 (δ.δ 0).δ) (K : Type) [Finite K] (w : ℕ → K → BldSpace δ) (y : K → Building H 3 (δ.δ 0).δ), (∀ i, HasPieces a t (w i) (α i)) → (∀ c, (y c).CylHolomorphic) →
    (∀ c, Tendsto (fun i => w i c) 𝒰 (𝓝 (bldClass (y c)))) → ∃ p, IsInterleaved 𝒰 α a t y p) : InterleaveAt δ 𝒰 t := fun a α K _ w y h1 h2 h3 => by
  classical
  obtain ⟨i₀, h0⟩ := h1.exists
  let g : ℕ → ℕ := fun i => if HasPieces a t (w i) (α i) then i else i₀
  have hg : ∀ᶠ i in (𝒰 : Filter ℕ), g i = i := h1.mono fun i hi => if_pos hi
  have hg' : ∀ i, HasPieces a t (w (g i)) (α (g i)) := fun i => by
    by_cases hi : HasPieces a t (w i) (α i)
    · simpa only [g, if_pos hi] using hi
    · simpa only [g, if_neg hi] using h0
  obtain ⟨p, p1, p2⟩ := h a (α ∘ g) K (w ∘ g) y hg' h2 fun c => (h3 c).congr' (hg.mono fun i hi => by simp only [comp_apply, hi])
  exact ⟨p, p1.congr' (hg.mono fun i hi => by simp only [comp_apply, hi]), p2⟩

/-- One floor. -/
theorem PiecesInterleaveOne.interleaveAt (h : PiecesInterleaveOne δ) {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) : InterleaveAt δ 𝒰 0 := interleaveAt_of_forall fun a α K _ w y h1 h2 h3 => by
  choose e he using fun i => (h1 i).2.2.2
  obtain ⟨p, p1, p2, p3, -, p5⟩ := h 𝒰 h𝒰 a α (fun i => (h1 i).1) (fun i => (h1 i).2.1) (fun i => (h1 i).2.2.1) K e y h2 fun c => (h3 c).congr fun i => (he i c).symm
  exact ⟨p, p1, p2, p3, Nat.zero_le _, p5⟩

/-- The classes of convergent buildings. -/
theorem eventually_cls {l : Filter ℕ} {α : ℕ → Building H 3 (δ.δ 0).δ} {p : Building H 3 (δ.δ 0).δ} (h : Tendsto (fun i => bldClass (α i)) l (𝓝 (bldClass p))) : ∀ᶠ i in l, (α i).cls = p.cls :=
  (h.eventually ((isClopen_classSet p.cls).2.mem_nhds (mem_classSet_iff.2 rfl))).mono fun _ hi => mem_classSet_iff.1 hi

theorem Building.inv_eq_of_cls {α β : Building H 3 (δ.δ 0).δ} (h : α.cls = β.cls) : α.inv = β.inv := by rw [← α.inv_cls, h, β.inv_cls]

/-- The invariant of a building with one floor. -/
theorem Building.inv_of_top_eq_zero {α : Building H 3 (δ.δ 0).δ} (h : α.data.top = 0) : ∃ s, α.inv = (∑ c, (α.piece c).inv) + Invariants.cyl s := by
  classical
  obtain ⟨s, -, hs⟩ := Building.slab_floor (hk := le_rfl) (hδ := (δ.δ 0).pos) (α := α) 0
  have h1 : ∀ x, α.data.floor x = 0 := fun x => Nat.le_zero.1 ((α.isBuilding.floor_le x).trans h.le)
  rw [show {x | α.data.floor x = 0} = univ from eq_univ_of_forall h1, Finset.filter_true_of_mem (p := fun c : α.floorPieces => Building.pieceFloor c = 0) fun c _ => h1 _] at hs
  have h2 := BuildingData.slab_univ α
  rw [h] at h2
  exact ⟨s, h2.symm.trans hs⟩

/-- **The step**: a building with `t + 2` floors is stacked from its lowest floor and the other floors. -/
theorem InterleaveAt.succ {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {t : ℕ} (h0 : InterleaveAt δ 𝒰 0) (ht : InterleaveAt δ 𝒰 t) : InterleaveAt δ 𝒰 (t + 1) := interleaveAt_of_forall fun a α K _ w y h1 h2 h3 => by
  classical
  have := Fintype.ofFinite K
  -- the lowest floor and the rest
  have hcut : ∀ i, ∃ (L U : Building H 3 (δ.δ 0).δ) (M : Building.Matching L U) (φ : L.floorPieces ⊕ U.floorPieces → (α i).floorPieces), Nonempty (Building.Iso (Building.stack le_rfl (δ.δ 0).pos M) (α i)) ∧ L.CylHolomorphic ∧ U.CylHolomorphic ∧
      L.data.top = 0 ∧ U.data.top = t ∧ Bijective φ ∧ (∀ c, bldClass ((α i).piece (φ (.inl c))) = bldClass (L.piece c)) ∧ ∀ c, bldClass ((α i).piece (φ (.inr c))) = bldClass (U.piece c) := fun i => by
    obtain ⟨a1, a2, a3, -⟩ := h1 i
    let α' : Building.WithIface H 3 (δ.δ 0).δ 0 := ⟨α i, by change 0 < (α i).data.top; omega⟩
    have F := Building.stackCutIso le_rfl (δ.δ 0).pos α'
    set M := Building.cutMatching le_rfl (δ.δ 0).pos α'
    have hs : (Building.stack le_rfl (δ.δ 0).pos M).CylHolomorphic := Building.CylHolomorphic.iso F.symm a1
    obtain ⟨κ, k1, k2, k3⟩ := Building.exists_piecesEquiv_stack le_rfl (δ.δ 0).pos M
    obtain ⟨κ', k1', k2'⟩ := Building.exists_piecesEquiv F
    have hc : ∀ c, bldClass ((α i).piece (κ' c)) = bldClass ((Building.stack le_rfl (δ.δ 0).pos M).piece c) := fun c => by
      obtain ⟨g, -⟩ := k2' c
      exact ((buildingClass_eq_iff _).2 ⟨g⟩).symm
    refine ⟨_, _, M, κ' ∘ κ, ⟨F⟩, M.agree_low.cylHolomorphic (fun y => (M.agree_low.isTrivialCyl_iff M.floor_node y).1) hs, M.agree_upp.cylHolomorphic (fun y => (M.agree_upp.isTrivialCyl_iff M.floor_node y).1) hs, rfl, ?_, k1'.comp k1,
      fun c => (hc _).trans ((buildingClass_eq_iff _).2 (k2 c)), fun c => (hc _).trans ((buildingClass_eq_iff _).2 (k3 c))⟩
    rw [Building.top_upper]
    change (α i).data.top - (0 + 1) = t
    omega
  choose L U M φ F cL cU tL tU φb φL φU using hcut
  choose e he using fun i => (h1 i).2.2.2
  -- the pieces of the lowest floor
  obtain ⟨S, -, hS⟩ := exists_eventually_eq' 𝒰 (finite_univ (α := Set K)) (f := fun i => {c | ∃ b, φ i (.inl b) = e i c}) (.of_forall fun _ => mem_univ _)
  have hinv : ∀ᶠ i in (𝒰 : Filter ℕ), ∀ c, ((α i).piece (e i c)).inv = (y c).inv := eventually_all.2 fun c =>
    (eventually_cls ((h3 c).congr fun i => (he i c).symm)).mono fun i hi => Building.inv_eq_of_cls hi
  have inv_of : ∀ {β γ : Building H 3 (δ.δ 0).δ}, bldClass β = bldClass γ → β.inv = γ.inv := fun {β γ} h => Building.inv_eq_of_cls (mem_classSet_iff.1 ((show buildingClass δ β = buildingClass δ γ from h).symm ▸ mem_classSet_iff.2 rfl))
  -- the equivalences and the invariants
  have hsplit : ∀ᶠ i in (𝒰 : Filter ℕ), (∃ f : S ≃ (L i).floorPieces, ∀ c, bldClass ((L i).piece (f c)) = w i c.1) ∧ (∃ g : ↥Sᶜ ≃ (U i).floorPieces, ∀ c, bldClass ((U i).piece (g c)) = w i c.1) := by
    filter_upwards [hS] with i hi
    obtain ⟨⟨f, hf⟩, g, hg⟩ := exists_split_equiv (φb i) (e i) hi.symm
    exact ⟨⟨f, fun c => (φL i _).symm.trans ((congrArg (fun b => bldClass ((α i).piece b)) (hf c)).trans (he i _))⟩, g, fun c => (φU i _).symm.trans ((congrArg (fun b => bldClass ((α i).piece b)) (hg c)).trans (he i _))⟩
  have hsum : ∀ᶠ i in (𝒰 : Filter ℕ), (∑ c, ((L i).piece c).inv) = ∑ c : S, (y c.1).inv ∧ (∑ c, ((U i).piece c).inv.1) = ∑ c : ↥Sᶜ, (y c.1).inv.1 := by
    filter_upwards [hsplit, hinv] with i ⟨⟨f, hf⟩, g, hg⟩ hi
    exact ⟨(Fintype.sum_equiv f _ _ fun c => ((inv_of ((hf c).trans (he i c.1).symm)).trans (hi c.1)).symm).symm,
      (Fintype.sum_equiv g _ _ fun c => (congrArg Prod.fst ((inv_of ((hg c).trans (he i c.1).symm)).trans (hi c.1))).symm).symm⟩
  have hcomp : ∀ i, a.inv = (L i).inv.comp (U i).inv := fun i => by
    rw [← (h1 i).2.1, Building.inv_cls, ← Building.inv_stack (hk := le_rfl) (hδ := (δ.δ 0).pos) (M i)]
    exact (Building.inv_iso (F i).some le_rfl (δ.δ 0).pos (δ.δ 0).lt)
  have hL : ∀ᶠ i in (𝒰 : Filter ℕ), (L i).inv ∈ (fun s => (∑ c : S, (y c.1).inv) + Invariants.cyl s) '' Iic a.inv.2.1 := by
    filter_upwards [hsum] with i hi
    obtain ⟨s, hs⟩ := Building.inv_of_top_eq_zero (tL i)
    rw [hi.1] at hs
    refine ⟨s, ?_, hs.symm⟩
    have h4 : a.inv.2.1 = (L i).inv.2.1 := by rw [hcomp i]; rfl
    rw [mem_Iic, h4, hs]
    exact Multiset.le_add_left _ _
  obtain ⟨tL', -, hL'⟩ := exists_eventually_eq' 𝒰 ((finite_Iic _).image _) hL
  have hU' : ∀ᶠ i in (𝒰 : Filter ℕ), (U i).inv = (∑ c : ↥Sᶜ, (y c.1).inv.1, tL'.2.2, a.inv.2.2) := by
    filter_upwards [hsum, hL'] with i hi hi'
    refine Prod.ext ((Building.inv_fst_eq_sum le_rfl (δ.δ 0).pos _).trans hi.2) (Prod.ext ?_ (congrArg (fun t : Invariants H => t.2.2) (hcomp i)).symm)
    exact (M i).labels_eq.symm.trans (by rw [hi'])
  have card_le : ∀ {T : Type} [Fintype T] {β : Building H 3 (δ.δ 0).δ}, (T ≃ β.floorPieces) → β.floorPieces.card ≤ Fintype.card T := fun {T} _ {β} f => by
    rw [Fintype.card_congr f, Fintype.card_coe]
  obtain ⟨aL, -, hcL⟩ := exists_eventually_eq' 𝒰 (Building.finite_cls (δ.δ 0).δ tL' (Fintype.card S)) (f := fun i => (L i).cls) (by
    filter_upwards [hsplit, hL'] with i ⟨⟨f, _⟩, _⟩ hi
    exact ⟨L i, hi, card_le f, rfl⟩)
  obtain ⟨aU, -, hcU⟩ := exists_eventually_eq' 𝒰 (Building.finite_cls (δ.δ 0).δ _ (Fintype.card ↥Sᶜ)) (f := fun i => (U i).cls) (by
    filter_upwards [hsplit, hU'] with i ⟨_, ⟨g, _⟩⟩ hi
    exact ⟨U i, hi, card_le g, rfl⟩)
  -- the limits of the two parts
  obtain ⟨p₁, p1, p2, p3, p4, p5⟩ := h0 aL L S (fun i c => w i c.1) (fun c => y c.1) (by
    filter_upwards [hsplit, hcL] with i hi hi'
    exact ⟨cL i, hi', tL i, hi.1⟩) (fun c => h2 c.1) fun c => h3 c.1
  obtain ⟨p₂, q1, q2, q3, q4, q5⟩ := ht aU U ↥Sᶜ (fun i c => w i c.1) (fun c => y c.1) (by
    filter_upwards [hsplit, hcU] with i hi hi'
    exact ⟨cU i, hi', tU i, hi.2⟩) (fun c => h2 c.1) fun c => h3 c.1
  obtain ⟨M₀, hM₀⟩ := Building.exists_tendsto_stack h𝒰 p1 q1 M
  have hlim : Tendsto (fun i => bldClass (α i)) 𝒰 (𝓝 (bldClass (Building.stack le_rfl (δ.δ 0).pos M₀))) := hM₀.congr fun i => (buildingClass_eq_iff _).2 (F i)
  refine ⟨Building.stack le_rfl (δ.δ 0).pos M₀, hlim, Building.stdCyl_iff.1 ((Building.stdCyl_iff.2 p2).stack (Building.stdCyl_iff.2 q2) M₀), ?_, ?_, fun b => ?_⟩
  · obtain ⟨i, hi⟩ := (eventually_cls hlim).exists
    exact hi.symm.trans (h1 i).2.1
  · rw [Building.top_stack]; omega
  · obtain ⟨κ, k1, k2, k3⟩ := Building.exists_piecesEquiv_stack le_rfl (δ.δ 0).pos M₀
    obtain ⟨b | b, rfl⟩ := k1.2 b
    · obtain ⟨c, b', h4⟩ := p5 b
      exact ⟨c.1, b', ((buildingClass_eq_iff _).2 (k2 b)).trans h4⟩
    · obtain ⟨c, b', h4⟩ := q5 b
      exact ⟨c.1, b', ((buildingClass_eq_iff _).2 (k3 b)).trans h4⟩

/-- Every floor contains a piece. -/
theorem Building.top_lt_card_pieces (α : Building H 3 (δ.δ 0).δ) : α.data.top < Nat.card α.floorPieces := by
  have h1 : ∀ j : Fin (α.data.top + 1), ∃ c : α.floorPieces, Building.pieceFloor c = j := fun j => by
    obtain ⟨x, hx, hx'⟩ := α.isBuilding.nontrivial j (Nat.lt_succ_iff.1 j.2)
    obtain ⟨c, hc⟩ := Building.exists_pieceSet hx'
    exact ⟨c, (Building.floor_of_mem_pieceSet hc).symm.trans hx⟩
  choose f hf using h1
  have h2 := Nat.card_le_card_of_injective f fun j j' h => Fin.ext ((hf j).symm.trans (h ▸ hf j'))
  rw [Nat.card_fin] at h2
  exact h2

/-- **The interleaving of limits for one floor gives the interleaving of limits for all buildings.** -/
theorem PiecesInterleaveOne.interleave (h : PiecesInterleaveOne δ) : PiecesInterleave δ := fun 𝒰 h𝒰 a α h1 h2 K _ e y h3 h4 => by
  have h0 := h.interleaveAt h𝒰
  have hall : ∀ t, InterleaveAt δ 𝒰 t := fun t => by
    induction t with
    | zero => exact h0
    | succ t ih => exact h0.succ h𝒰 ih
  obtain ⟨t, -, ht⟩ := exists_eventually_eq' 𝒰 (finite_Iio (Nat.card K)) (f := fun i => (α i).data.top) (.of_forall fun i => by
    rw [Nat.card_congr (e i)]; exact (α i).top_lt_card_pieces)
  obtain ⟨p, p1, p2, p3, p4, p5⟩ := hall t a α K (fun i c => bldClass ((α i).piece (e i c))) y (ht.mono fun i hi => ⟨h1 i, h2 i, hi, e i, fun _ => rfl⟩) h3 h4
  exact ⟨p, p1, p2, p3, ht.mono fun i hi => hi.trans_le p4, p5⟩

theorem piecesInterleave_iff_one : PiecesInterleave δ ↔ PiecesInterleaveOne δ := ⟨PiecesInterleave.one, PiecesInterleaveOne.interleave⟩

end SFT
