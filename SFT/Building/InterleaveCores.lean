import SFT.Building.InterleaveCylStrand
import SFT.Building.InterleaveStrandCover
import SFT.Building.InterleaveNodes
import SFT.Building.InterleaveCore
import SFT.Building.InterleaveLevels

/-!
# Interleaving: the maps on the cores

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4 and 12.3.

* `InterleaveData.CylLim`: at the point `x` of a trivial cylinder of `B` the maps converge on the cylinder, in the sense of `CylReads`.
* `InterleaveData.IsRead.cylLim_part`: this holds for the trivial cylinders on the dropped floors of the parts `W_c`.
* **`InterleaveData.IsRead.exists_core`**: maps which are put together from the maps of the sequences and trivial cylinders converge off the discs, if they converge on the cylinders of the columns.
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

namespace InterleaveData

variable {K S : Type} [Finite K] {𝒰 : Ultrafilter ℕ} {z : K → ℕ → Building H 3 (δ.δ 0).δ} {col : S → orbits H} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {D : InterleaveData 𝒰 z col hβ} {βs : ℕ → Building H 3 (δ.δ 0).δ} {C₀ : FamConv D.𝓕 D.L β D.v₀ (𝒰 : Filter ℕ) βs}
  {γ : ∀ (s : S) (i : ℕ), ColumnData D.B (D.U s) D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i) → EmbeddedLoop E Q} {τ : ∀ (s : S) (i : ℕ), ColumnData D.B (D.U s) D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i) → ℝ}
  {a₂ : ∀ i, (C₀.srf i).S → ℝ} {u₂ : ∀ i, (C₀.srf i).S → Q}

variable (D C₀ a₂ u₂) in
/-- **The maps converge on the trivial cylinder through `x`**, with the ends `y` and `y'`. -/
def CylLim (x : (NodedSurface.sigma D.Y).S) : Prop :=
  ∃ y y', D.B.IsCylPair y y' ∧ x ∈ connectedComponent y ∧ (CylReads δ D.N D.B (𝒰 : Filter ℕ) (fun i => C₀.rdH i (C₀.r i) (a₂ i) (u₂ i)) (mapOf δ D.𝓕.𝔅 D.L D.hB D.v₀) y y' ∨
    CylReads δ D.N D.B (𝒰 : Filter ℕ) (fun i => C₀.rdH i (C₀.r i) (a₂ i) (u₂ i)) (mapOf δ D.𝓕.𝔅 D.L D.hB D.v₀) y' y)

/-- The conclusion at one step of a chain. -/
lemma cylLim_of_dir {d : Bool} {x a b : (NodedSurface.sigma D.Y).S} (h : CylDir D.B d a b) (hx : x ∈ connectedComponent a)
    (hr : CylReads δ D.N D.B (𝒰 : Filter ℕ) (fun i => C₀.rdH i (C₀.r i) (a₂ i) (u₂ i)) (mapOf δ D.𝓕.𝔅 D.L D.hB D.v₀) b a) : D.CylLim C₀ a₂ u₂ x := by
  cases d
  · have h : D.B.IsCylPair b a := h
    exact ⟨b, a, h, by rw [connectedComponent_eq h.2.2.1]; exact hx, .inl hr⟩
  · exact ⟨a, b, h, hx, .inr hr⟩

/-- **The trivial cylinders on the dropped floors of a part.** -/
theorem IsRead.cylLim_part (h : D.IsRead C₀ γ τ a₂ u₂) (c : K) {x : (NodedSurface.sigma D.Y).S} (hx : x ∈ D.W c) (hk : ¬ D.B.Kept (D.W c) (D.B.floor x)) : D.CylLim C₀ a₂ u₂ x := by
  have hW := D.placed.range c
  have hD := D.placed.drop c
  have ht := D.hB.floor_le
  have htr := BuildingData.not_kept hx hk
  have hloop : ∀ {P : orbits H} {g : EmbeddedLoop E Q} {x₀ : (NodedSurface.sigma D.Y).S}, D.L.γ x₀ = g.1 → D.B.orbit x₀ = some P → ∀ x, D.B.orbit x = some P → D.L.γ x = g.1 := fun e hP x hx => by
    rw [← e]; exact D.hL x _ (hx.trans hP.symm) (by rw [hx]; rfl)
  have hs := D.nat.strFix D.one C₀
  have hcyl : ∀ {d : Bool} {P : orbits H} {g : EmbeddedLoop E Q} {x y : (NodedSurface.sigma D.Y).S} {w : List (Step D.B)}, g ∈ P.1.reps → IsWalk D.𝓕.𝔅 D.L D.v₀ d P g x w y → (∀ σ ∈ w, D.B.IsTrivialCyl σ.p) → ∀ σ ∈ w, FamConv.CylOn D.B (cylSet D.B) σ := fun hg hw ht σ hσ =>
    (hw.isCylStep hσ).cylOn D.center D.holCyl hg (ht σ hσ)
  -- a cylinder on a chain which begins at a free puncture
  have hfree : ∀ (d : Bool) (z₀ z : IfacePair D.B) (y' : FreePunct (D.C c)), D.ε c y'.1 = src d z₀ → StepsTo D.B (D.W c) d z₀ z → x ∈ connectedComponent (dst d z) → D.CylLim C₀ a₂ u₂ x := fun d z₀ z y' hx' hR hxz => by
    obtain ⟨P, g, w₁, σ, w₂, y, hg, e, hP, hw, hwt, hyd, hd, rfl⟩ := h.exists_strand c y' hx' hR
    have ht₁ : D.B.IsTrivialCyl (dst d σ.z) := (BuildingData.isTrivialCyl_congr (connectedComponent_eq hxz)).2 htr
    obtain ⟨m, -, -, hσ, -⟩ := hw.split
    obtain ⟨ci, c₁, f, f₀, k1, k2, k3, -, k4⟩ := FamConv.exists_form_end (D.disc c) (D.L.loopRestr D.hL (D.hR c) (D.hC c)) (D.mapOf_part c) (D.hR c).orbit (hloop e hP) hs y' hd hP hx' hw (hcyl hg hw hwt) (.free y.2 hyd)
    refine cylLim_of_dir (hσ.cylDir ht₁) hxz (C₀.cylReads_of_strand D.center D.discs hg (hloop e hP) h.rr_pos hw ht₁ k1 k2 (smallTails_end hβ k3) (fun M => .of_forall fun i => WithTop.coe_lt_top _) ?_)
    filter_upwards [k4, h.partOn c] with i a1 a2 using a1 _ _ a2
  -- a cylinder on a chain at an interface pair
  have hchain : ∀ (z₀ z : IfacePair D.B) (z' : IfacePair (D.C c)), D.ε c z'.1.1 = z₀.1.1 → StepsTo D.B (D.W c) true z₀ z → x ∈ connectedComponent z.1.2 → D.CylLim C₀ a₂ u₂ x := fun z₀ z z' hx' hR hxz => by
    obtain ⟨P, g, z₁, z₂, w, hg, e, hP, -, hx, hy, hw, hwt, hρ⟩ := h.hasChain c z'
    obtain rfl : z₁ = z₀ := src_inj true (hx.symm.trans hx')
    have hk₂ : D.B.Kept (D.W c) (D.B.floor z₂.1.2) := by rw [← hy]; exact (kept_part c z'.1.2).2
    rcases hR.mem_walk hw fun z' e' => by
      obtain rfl : z₂ = z' := src_inj true e'
      exact hk₂ with ⟨w₁, σ, w₂, rfl, rfl⟩ | h5
    · have ht₁ : D.B.IsTrivialCyl (dst true σ.z) := (BuildingData.isTrivialCyl_congr (connectedComponent_eq hxz)).2 htr
      obtain ⟨m, -, -, hσ, hw₂⟩ := hw.split
      obtain ⟨ci, c₁, ax, ay, ax₀, ay₀, k1, k2, k3, k4, -, -, k5⟩ := FamConv.exists_form_neck hβ (D.disc c) (D.L.loopRestr D.hL (D.hR c) (D.hC c)) (D.mapOf_part c) (D.hR c).orbit (hloop e hP) h.rr_pos hs hP hx hy hw (hcyl hg hw hwt) hρ
      refine cylLim_of_dir (hσ.cylDir ht₁) hxz (C₀.cylReads_of_strand D.center D.discs hg (hloop e hP) h.rr_pos hw ht₁ k1 k2 (smallTails_neck hβ k3 k4 (fun i => (C₀.tot' i z₂ (w₁ ++ σ :: w₂)).1) fun i => (C₀.tot' i z₂ (w₁ ++ σ :: w₂)).2) (fun M => ?_) ?_)
      · have hl : ∀ᶠ i in (𝒰 : Filter ℕ), ∀ z, 0 < C₀.rr z i → 0 ≤ C₀.len z i := by
          have := Fintype.ofFinite (IfacePair D.B)
          exact eventually_all.2 fun z => (C₀.eventually_len z 0).mono fun i h h' => (h h').le
        filter_upwards [h.rr_pos, hl, C₀.eventually_len z₂ M] with i b1 b2 b3
        have b4 := (C₀.walkPt_add [] w₂ hw₂ (fun σ _ => b1 σ.z) b2).1
        have b5 := hσ.discs.nonneg
        have b6 := b3 (b1 z₂)
        refine WithTop.coe_lt_coe.2 ?_
        change _ < (C₀.tot i (w₁ ++ σ :: w₂) + (C₀.len z₂ i, C₀.twi z₂ i)).1
        rw [FamConv.tot_append]
        change _ < (C₀.tot i w₁).1 + (C₀.len σ.z i + σ.e.1 + (C₀.tot i w₂).1) + C₀.len z₂ i
        linarith
      · filter_upwards [k5, h.partOn c] with i a1 a2 using a1 _ _ a2
    · obtain rfl : z₂ = z := src_inj true h5
      exact absurd (by rwa [D.hB.floor_component hxz]) hk
  -- the two ends of the cylinder
  obtain ⟨q, p, hp, hxq⟩ : ∃ q p, D.B.IsCylPair q p ∧ x ∈ connectedComponent q := by
    obtain ⟨p, h1, q, h2, h3, h4, -⟩ := BuildingData.IsTrivialCyl.exists_punct D.hB htr
    have e := connectedComponent_eq h4
    exact ⟨q, p, ⟨h2, h1, e ▸ h3, (BuildingData.isTrivialCyl_congr e).1 htr⟩, e ▸ mem_connectedComponent⟩
  have hqW : q ∈ D.W c := hW.mem_component D.hB hx (by rw [← connectedComponent_eq hxq]; exact mem_connectedComponent)
  have hpW := hW.mem_component D.hB hqW hp.2.2.1
  have hqf := D.hB.floor_component hxq
  have hpf := hp.floor_eq D.hB
  have hxp : x ∈ connectedComponent p := by rw [← connectedComponent_eq hp.2.2.1]; exact hxq
  by_cases hlow : ∃ j, D.B.Kept (D.W c) j ∧ j ≤ D.B.floor x
  · -- the cylinder is entered from below
    obtain ⟨j, hj, hj'⟩ := hlow
    have hne : j ≠ D.B.floor x := fun e => hk (e ▸ hj)
    obtain ⟨p₁, hp₁, hpq⟩ : ∃ p₁ ∈ D.W c, D.B.IsIface p₁ q := by
      by_contra hcon
      push Not at hcon
      have := hW.neg q hqW hp.1 fun w hw hwW => hcon w hwW hw
      omega
    have hf := hpq.2
    obtain ⟨z₀, hR, k1, k2, k3⟩ := exists_stepsTo (hB := D.hB) hW true D.B.top ⟨(p₁, q), hpq⟩ hp₁ hqW ⟨j, hj, by change j ≤ D.B.floor p₁; omega, (ht _).trans (Nat.le_add_left _ _)⟩
    obtain ⟨x', hx'⟩ := exists_part c k1 k3
    rcases (hD.posAll x').1 (by rw [hx']; exact .inr ⟨_, z₀.2⟩) with h4 | ⟨y', h4⟩
    · exact hfree true z₀ _ ⟨x', .inr h4⟩ hx' hR hxq
    · exact hchain z₀ _ ⟨(x', y'), h4⟩ hx' hR hxq
  · -- the cylinder is entered from above
    push Not at hlow
    obtain ⟨j, hj⟩ := exists_kept (D := D) c
    have hjx := hlow j hj
    have hjt : j ≤ D.B.top := by obtain ⟨x, -, rfl, -⟩ := hj; exact ht x
    obtain ⟨q₁, hq₁, hpq⟩ : ∃ q₁ ∈ D.W c, D.B.IsIface p q₁ := by
      by_contra hcon
      push Not at hcon
      have := hW.pos p hpW hp.2.1 fun w hw hwW => hcon w hwW hw
      omega
    have hf := hpq.2
    obtain ⟨z₀, hR, k1, k2, k3⟩ := exists_stepsTo (hB := D.hB) hW false D.B.top ⟨(p, q₁), hpq⟩ hpW hq₁ ⟨j, hj, by change D.B.floor q₁ ≤ j; omega, hjt.trans (Nat.le_add_left _ _)⟩
    obtain ⟨x', hx'⟩ := exists_part c k1 k3
    rcases (hD.negAll x').1 (by rw [hx']; exact .inr ⟨_, z₀.2⟩) with h4 | ⟨y', h4⟩
    · exact hfree false z₀ _ ⟨x', .inl h4⟩ hx' hR hxp
    · exfalso
      obtain ⟨R, hc⟩ := (hD.iface _ _).1 h4
      have h5 := (hc.floors D.hB).1
      rw [hx'] at h5
      have h6 := (kept_part c y').2
      have h7 := hlow _ h6
      exact hR.floors (hB := D.hB) _ ⟨by change D.B.floor q₁ ≤ _; omega, h5⟩ h6

/-- The gluing parameters are small. -/
theorem eventually_gluePar_le {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P₀ F₀ : Set (NodedSurface.sigma Y).S} {N : ℕ} {𝓕 : BuildingFamily B P₀ F₀} {L : BaseLoops B N}
    {β : ℝ → ℝ} {v₀ : (ZSp δ hB N) 0} {l : Filter ℕ} {αs : ℕ → Building H 3 (δ.δ 0).δ} (C : FamConv 𝓕 L β v₀ l αs) : ∀ᶠ i in l, ∀ y ∉ deep 𝓕.𝔅 hB 2, y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1) := by
  set w₀ : (ZSp δ hB N) 0 := ZSp.mk (ZSp.par v₀) 0
  have hl : Tendsto (fun i => (C.pp i).1) l (𝓝 (𝓕.pZero N hB w₀).1) := by
    refine C.r_lim.prodMk_nhds (C.a_lim.prodMk_nhds ?_)
    exact C.P_lim.prodMk_nhds tendsto_const_nhds
  have h4 : ∀ᶠ i in l, ∀ c (x : nodalPts (Y c)), ‖(gluePar (C.pp i).1 c).at' x‖ ≤ Real.exp (-2 * Real.pi * 2) := eventually_all.2 fun c => eventually_all.2 fun x => by
    have h5 := (((PlumbingPar.continuous_at' x).tendsto _).comp ((SFT.Perturbation.tendsto_gluePar (mem_glueDom_of_zero (x := (𝓕.pZero N hB w₀).1) rfl rfl) c).comp hl)).norm
    rw [show gluePar (𝓕.pZero N hB w₀).1 = 0 from gluePar_center w₀] at h5
    exact (h5.eventually (gt_mem_nhds (show ‖(0 : MultiPar Y) c |>.at' x‖ < Real.exp (-2 * Real.pi * 2) from (norm_zero (E := ℂ)).le.trans_lt (Real.exp_pos _)))).mono fun i h => h.le
  exact h4.mono fun i h y hy => mem_dom_of_notMem_deep 𝓕.𝔅 h hy

/-- **(A) The cores.** If the maps converge on the cylinders of the columns, then off the discs they are given by a convergent sequence of elements of the space of maps, whose limit is given by the map of `v₀`. -/
theorem IsRead.exists_core (h : D.IsRead C₀ γ τ a₂ u₂) (hcol : ∀ s, ∀ x ∈ D.U s, D.CylLim C₀ a₂ u₂ x) :
    ∃ (core : ℕ → ((endSystem δ D.hB).sp (Tgt D.N) 3 (by norm_num)) 0) (core₀ : ((endSystem δ D.hB).sp (Tgt D.N) 3 (by norm_num)) 0), Tendsto core (𝒰 : Filter ℕ) (𝓝 core₀) ∧
      (∀ᶠ i in (𝒰 : Filter ℕ), ∀ y ∉ deep D.𝓕.𝔅 D.hB 2, (endSystem δ D.hB).ev (Tgt D.N) (by norm_num) 0 y (core i) = C₀.rdH i (C₀.r i) (a₂ i) (u₂ i) y) ∧
      ∀ y ∉ deep D.𝓕.𝔅 D.hB 2, (endSystem δ D.hB).ev (Tgt D.N) (by norm_num) 0 y core₀ = mapOf δ D.𝓕.𝔅 D.L D.hB D.v₀ y := by
  classical
  -- one trivial cylinder
  let CP : Type := {x : (NodedSurface.sigma D.Y).S × (NodedSurface.sigma D.Y).S // D.B.IsCylPair x.1 x.2 ∧ D.CylLim C₀ a₂ u₂ x.1}
  have : Finite CP := by
    have h1 : ({x : (NodedSurface.sigma D.Y).S × (NodedSurface.sigma D.Y).S | D.B.IsCylPair x.1 x.2 ∧ D.CylLim C₀ a₂ u₂ x.1}).Finite :=
      (D.hB.finite_punct.prod D.hB.finite_punct).subset fun x hx => ⟨Or.inr hx.1.1, Or.inl hx.1.2.1⟩
    exact h1.to_subtype
  have := Fintype.ofFinite CP
  have h1 : ∀ x : CP, ∃ (y : ℕ → ((endSystem δ D.hB).sp (Tgt D.N) 3 (by norm_num)) 0) (y₀ : ((endSystem δ D.hB).sp (Tgt D.N) 3 (by norm_num)) 0), Tendsto y (𝒰 : Filter ℕ) (𝓝 y₀) ∧
      (∀ᶠ i in (𝒰 : Filter ℕ), ∀ z ∈ connectedComponent x.1.1, z ∉ deep D.𝓕.𝔅 D.hB 2 → (endSystem δ D.hB).ev (Tgt D.N) (by norm_num) 0 z (y i) = C₀.rdH i (C₀.r i) (a₂ i) (u₂ i) z) ∧
      (∀ z ∈ connectedComponent x.1.1, z ∉ deep D.𝓕.𝔅 D.hB 2 → (endSystem δ D.hB).ev (Tgt D.N) (by norm_num) 0 z y₀ = mapOf δ D.𝓕.𝔅 D.L D.hB D.v₀ z) ∧
      ∀ z ∉ connectedComponent x.1.1, (∀ i, (endSystem δ D.hB).ev (Tgt D.N) (by norm_num) 0 z (y i) = 0) ∧ (endSystem δ D.hB).ev (Tgt D.N) (by norm_num) 0 z y₀ = 0 := fun ⟨⟨q, p⟩, hp, y, y', hy, hqy, hr⟩ => by
    have e := connectedComponent_eq hqy
    have e' := connectedComponent_eq hy.2.2.1
    have hyp : y ∈ (endSystem δ D.hB).pts := (mem_pts_iff D.hB).2 (.inl (.inr hy.1))
    have hyp' : y' ∈ (endSystem δ D.hB).pts := (mem_pts_iff D.hB).2 (.inl (.inl hy.2.1))
    have hon : ∀ w ∈ (endSystem δ D.hB).pts, w ∈ connectedComponent y → w = y ∨ w = y' := fun w hw hw' => pts_of_cylPair D.hB hy hw hw'
    change ∃ (y : ℕ → ((endSystem δ D.hB).sp (Tgt D.N) 3 (by norm_num)) 0) (y₀ : ((endSystem δ D.hB).sp (Tgt D.N) 3 (by norm_num)) 0), Tendsto y (𝒰 : Filter ℕ) (𝓝 y₀) ∧
      (∀ᶠ i in (𝒰 : Filter ℕ), ∀ z ∈ connectedComponent q, _) ∧ (∀ z ∈ connectedComponent q, _) ∧ ∀ z ∉ connectedComponent q, _
    rw [← e]
    rcases hr with hr | hr
    · exact hr.exists_core D.𝓕.𝔅 hyp hyp' hon
    · rw [e']
      exact hr.exists_core D.𝓕.𝔅 hyp' hyp fun w hw hw' => (hon w hw (e' ▸ hw')).symm
  choose y y₀ y1 y2 y3 y4 using h1
  -- the sum over the cylinders
  have hdisj : ∀ x x' : CP, ∀ w, w ∈ connectedComponent x.1.1 → w ∈ connectedComponent x'.1.1 → x = x' := fun x x' w h1 h2 => by
    have e : connectedComponent x.1.1 = connectedComponent x'.1.1 := (connectedComponent_eq h1).trans (connectedComponent_eq h2).symm
    have a1 := pts_of_cylPair D.hB x'.2.1 ((mem_pts_iff D.hB).2 (.inl (.inr x.2.1.1))) (e ▸ mem_connectedComponent)
    have a2 := pts_of_cylPair D.hB x'.2.1 ((mem_pts_iff D.hB).2 (.inl (.inl x.2.1.2.1))) (e ▸ x.2.1.2.2.1)
    have hd := disjoint_left.1 D.hB.disjoint_punct
    refine Subtype.ext (Prod.ext (a1.resolve_right fun h3 => hd x'.2.1.2.1 (h3 ▸ x.2.1.1)) (a2.resolve_left fun h3 => hd x.2.1.2.1 (h3 ▸ x'.2.1.1)))
  obtain ⟨g, g₀, g1, g2, g3, g4⟩ := exists_core_sum (fun c => D.placed.drop c) (fun c => D.placed.range c) D.hC D.hB (fun c c' hc => disjoint_left.2 fun w hw hw' => by
      obtain ⟨a, rfl⟩ := hw
      obtain ⟨b, hb⟩ := hw'
      exact disjoint_left.1 (D.placed.disj c c' hc) (kept_part c a).1 (hb ▸ (kept_part c' b).1)) D.N
    (fun c => (D.conv c).core_lim) (y := fun i => ∑ x : CP, y x i) (y₀ := ∑ x : CP, y₀ x) (tendsto_finsetSum _ fun x _ => y1 x)
  -- the points off the kept floors lie on the cylinders
  have hcov : ∀ w, (∀ c, w ∉ range (D.ε c)) → ∃ x : CP, w ∈ connectedComponent x.1.1 := fun w hw => by
    have hl : D.CylLim C₀ a₂ u₂ w := by
      rcases D.placed.cover w with ⟨c, hc⟩ | ⟨s, hs⟩
      · exact h.cylLim_part c hc fun hk => by
          obtain ⟨x', hx'⟩ := exists_part c hc hk
          exact hw c ⟨x', hx'⟩
      · exact hcol s w hs
    obtain ⟨q, p, hp, hwq, hr⟩ := hl
    exact ⟨⟨(q, p), hp, q, p, hp, mem_connectedComponent, hr⟩, hwq⟩
  -- the discs of the parts
  have hdeep : ∀ c q, D.ε c q ∉ deep D.𝓕.𝔅 D.hB 2 → q ∉ deep (D.𝓕' c).𝔅 (D.hC c) 2 := fun c q hq hq' => hq (by
    obtain ⟨b, hb, w, hw, rfl⟩ := mem_iUnion₂.1 hq'
    have hb := (mem_pts_iff (D.hC c)).1 ((endSystem δ (D.hC c)).finite_pts.mem_toFinset.1 hb)
    exact mem_iUnion₂.2 ⟨D.ε c b, (endSystem δ D.hB).finite_pts.mem_toFinset.2 ((mem_pts_iff D.hB).2 ((D.hR c).mem_ends (D.hC c) hb)), w, hw, (D.disc c b hb w (closedBall_subset_closedBall (Necks.exp_le_one zero_le_two) hw)).symm⟩)
  have hnp : ∀ c q, q ∉ deep (D.𝓕' c).𝔅 (D.hC c) 2 → q ∉ (D.C c).punct := fun c q hq h1 => hq (pts_subset_deep _ ((mem_pts_iff (D.hC c)).2 (.inl h1)))
  refine ⟨g, g₀, g1, ?_, fun w hw => ?_⟩
  · filter_upwards [eventually_all.2 fun c => h.eventually_rd c, eventually_all.2 fun c => (D.conv c).core_eq, eventually_all.2 fun c => eventually_gluePar_le (D.conv c), eventually_gluePar_le C₀, eventually_all.2 y2] with i a1 a2 a3 a4 a5 w hw
    by_cases hw' : ∃ c, w ∈ range (D.ε c)
    · obtain ⟨c, q, rfl⟩ := hw'
      have hq := hdeep c q hw
      rw [(g2 i).1, a2 c q hq, a1 c q (hnp c q hq) (a3 c q hq) (a4 _ hw)]
    · push Not at hw'
      obtain ⟨x, hx⟩ := hcov w hw'
      rw [(g2 i).2 w hw', map_sum, Finset.sum_eq_single x (fun x' _ hne => (y4 x' w fun h1 => hne (hdisj _ _ w h1 hx)).1 i) (fun h1 => absurd (Finset.mem_univ x) h1), a5 x w hx hw]
  · by_cases hw' : ∃ c, w ∈ range (D.ε c)
    · obtain ⟨c, q, rfl⟩ := hw'
      have hq := hdeep c q hw
      rw [g3, (D.conv c).core₀_eq q hq, D.mapOf_part c q (hnp c q hq)]
    · push Not at hw'
      obtain ⟨x, hx⟩ := hcov w hw'
      rw [g4 w hw', map_sum, Finset.sum_eq_single x (fun x' _ hne => (y4 x' w fun h1 => hne (hdisj _ _ w h1 hx)).2) (fun h1 => absurd (Finset.mem_univ x) h1), y3 x w hx hw]

end InterleaveData

end SFT
