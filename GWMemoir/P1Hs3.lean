import GWMemoir.P1Hs2
import GWMemoir.P1WId19

/-!
# Every stable map with smooth domain lies on a chart at a smooth centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.10 (p. 68: at
every stable map of class `(3, δ₀)` there is a good uniformizing family, whose centre is smooth),
on the stratum of the stable maps without nodes, for genus `0`, three marked points and the class
`[ℙ¹]`.

* **`p1hs_dom_iso`**: a surface of arithmetic genus `0` without nodes, with three marked points, is
  isomorphic to `sphere3` (the uniformization theorem `p1ua_unif` and a Möbius map);
* `p1hsW α f = α.u ∘ f⁻¹` for an isomorphism `f` of the domain with `sphere3`; it is of class
  `H³_loc` and `C¹`, and has the class `[ℙ¹]` iff `α.u` has;
* **`p1hs_exists_of_hemi`**: `α` lies on the chart `Ψ_u` of every smooth `u` with
  `α.u(f⁻¹ y)` in the open hemisphere of `u(y)` for all `y`, for every radius above a bound;
  the condition holds if `u` has `C⁰`-distance `< 1` from `α.u ∘ f⁻¹` (`p1hs_hemi_of_dist`);
* **`p1hs_prop_3_10`**: every stable map without nodes lies on a chart at a smooth centre;
* **`p1hs_countable`**: countably many centres `u_n` and the radii `1, 2, 3, …` suffice, for all
  stable maps without nodes and all weights.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The domain -/

/-- **A surface of arithmetic genus `0` without nodes and with three marked points is
`sphere3`.** -/
theorem p1hs_dom_iso {X : NodalSurface 3} (hg : X.arithGenus = 0) (hn : X.nodes = ∅) :
    Nonempty (X.Iso sphere3) := by
  obtain ⟨h1, h2⟩ := p1so_tree X hg
  rw [hn, ncard_empty, zero_add] at h1
  obtain ⟨hs, ⟨C⟩⟩ := Nat.card_eq_one_iff_unique.1 h1.symm
  set x₀ : X.S := C.out
  obtain ⟨g, hP⟩ := p1ua_unif 3 X x₀ (h2 C)
  have hc : ∀ y, y ∈ connectedComponent x₀ := fun y => p1soK_eq.1 (hs.elim _ _)
  have hsur : ∀ y, ∃ q, g q = y := fun y => by
    have := hc y
    rwa [← hP.range_eq] at this
  choose r hr using fun i => hsur (X.marked i)
  obtain ⟨p, hp⟩ := p1so_conf (q := r) fun i j h => X.marked.injective (by rw [← hr, ← hr, h])
  obtain ⟨ψ, hψh, hψ⟩ := p1so_union (k := 0) (fun _ => x₀) (fun _ => g ∘ (p1MobAut p).φ)
    (fun _ => hP.comp _) (fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _) fun y => ⟨0, hc y⟩
  have hψ' : ∀ y, ψ (g (p1Mob p y)) = y := fun y => hψ 0 y
  exact ⟨{
    φ := ψ
    holo := hψh
    marked := fun i => by
      have h3 : g (p1Mob p (pt i)) = X.marked i := by rw [p1Mob_eval, hp, hr]
      exact (congrArg ψ h3.symm).trans (hψ' (pt i))
    nodes := by rw [hn, image_empty]; rfl }⟩

/-- An isomorphism of surfaces is biholomorphic. -/
lemma p1hs_iso_holo {m : ℕ} {X Y : NodalSurface m} (f : X.Iso Y) : P1hsHolo f.φ := f.holo

/-! ## 2. The map read on `sphere3` -/

section Read

variable {d : ℝ} {α : StableMap omS2 3 3 d} (f : α.dom.Iso sphere3)

include f in
lemma p1hs_nodes_empty : α.dom.nodes = ∅ := by
  have h := f.nodes
  rw [show sphere3.nodes = ∅ from rfl] at h
  exact image_eq_empty.1 h

/-- **The map `α.u` read on `sphere3`.** -/
def p1hsW : sphere3.S → S2 := fun y => α.u (f.symm.φ y)

lemma p1hsW_apply (x : α.dom.S) : p1hsW f (f.φ x) = α.u x :=
  congrArg α.u (f.φ.symm_apply_apply x)

lemma p1hsW_comp : p1hsW f ∘ f.φ = α.u := funext (p1hsW_apply f)

lemma p1hsW_continuous : Continuous (p1hsW f) := α.continuous.comp f.symm.φ.continuous

include f in
lemma p1hs_hloc (x : α.dom.S) : α.dom.IsHlocNear (E := E2) 3 α.u x :=
  α.regular x fun p hp => by rw [p1hs_nodes_empty f] at hp; exact absurd hp (notMem_empty p)

theorem p1hsW_sobInvHloc (y : sphere3.S) : SobInvHloc 3 (fun y => (p1hsW f y : E3)) y :=
  p1wi_fun_iso f.symm (g := fun x => (α.u x : E3))
    (p1wi_hloc_of_isHlocNear α.continuous (p1hs_hloc f _))

theorem p1hsW_contMDiff : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (p1hsW f) := fun y =>
  (p1so_contMDiffAt_of_isHlocNear α.dom le_rfl α.continuous (p1hs_hloc f _)).comp y
    ((f.symm.φ.contMDiff y).of_le (by simp))

/-- **The class of the map read on `sphere3`.** -/
theorem p1hsW_class : P1soClass sphere3 (p1hsW f) ↔ P1soClass α.dom α.u := by
  rw [← p1hs_class_iso (p1hs_iso_holo f) (p1hsW_contMDiff f), p1hsW_comp]

/-- `C⁰`-distance `< 1` puts the values into the open hemispheres. -/
lemma p1hs_hemi_of_dist {a b : S2} (h : dist a b < 1) : a ∈ ncM_hemi b := p1zf_inner_pos h

/-- **The section of a stable map at every smooth centre in the same hemispheres**: if
`α.u(f⁻¹ y)` lies in the open hemisphere of `u(y)` for all `y`, then `α` is represented in the
model at the centre `u` in every ball which contains the section `ex_u⁻¹ ∘ α.u ∘ f⁻¹`. -/
theorem p1hs_rep_of_hemi (C : P1ggCentre) (hh : ∀ y, p1hsW f y ∈ ncM_hemi (C.u y)) :
    ∃ x : C.W 0, ∀ R (hx : x ∈ ball (0 : C.W 0) R), p1ggcRep C R α (ULift.up ⟨x, hx⟩) := by
  obtain ⟨u, hu, A, hA, δ, h0, hmono⟩ := C
  set C : P1ggCentre := ⟨u, hu, A, hA, δ, h0, hmono⟩ with hC
  have hws := p1hsW_sobInvHloc f
  refine ⟨⟨p1g7Blocks hu hh hws C.hA δ h0 hmono, p1g7_mem hu hh hws C.hA δ h0 hmono⟩,
    fun R hx => ?_⟩
  have hc := p1g6_isContSection hu.continuous (p1g7_continuous_w hws) hh
  have hr := p1g7_isRep hu hh hws C.hA δ h0 hmono
  refine ⟨⟨p1g6Eta u (p1hsW f), hc, hr⟩, f, fun η hc' hr' y => ?_⟩
  have e : η = p1g6Eta u (p1hsW f) := p1n_rep_unique δ h0 hmono hu.continuous C.A hc' hr' hc hr
  rw [e]
  exact (p1g6_ex_eta hh (f.φ y)).trans (p1hsW_apply f y)

/-- The class of the centres in the same hemispheres. -/
theorem p1hs_class_of_hemi (hcl : P1soClass α.dom α.u) {u : sphere3.S → S2}
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hh : ∀ y, p1hsW f y ∈ ncM_hemi (u y)) :
    P1soClass sphere3 u :=
  (p1hs_class_hemi (p1hsW_contMDiff f) (hu.of_le (by simp)) hh).1 ((p1hsW_class f).2 hcl)

/-- **Every smooth `u` in the same hemispheres is the centre of a chart through `α`**, for every
radius above a bound. -/
theorem p1hs_exists_of_hemi {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    (hcl : P1soClass sphere3 u) (hh : ∀ y, p1hsW f y ∈ ncM_hemi (u y)) (δ : ℕ → ℝ)
    (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    ∃ R₀ : ℝ, ∀ R (hR : 0 < R), R₀ < R → ∃ z : (p1hsUnif (p1hsAt hu hcl δ h0 hmono) hR d).O,
      Nonempty (α.Iso ((p1hsUnif (p1hsAt hu hcl δ h0 hmono) hR d).obj z).1) := by
  obtain ⟨x, hx⟩ := p1hs_rep_of_hemi f (p1hsAt hu hcl δ h0 hmono).C hh
  exact ⟨‖x‖, fun R hR hRx => ⟨ULift.up ⟨x, mem_ball_zero_iff.2 hRx⟩,
    p1hs_iso_of_rep (K := p1hsAt hu hcl δ h0 hmono) (hx R _)⟩⟩

end Read

/-! ## 3. Proposition 3.10 without nodes -/

/-- **Memoir Proposition 3.10 for the stable maps without nodes**: every stable map of class
`(3, d)` of arithmetic genus `0`, with three marked points, without nodes and of the class `[ℙ¹]`
is isomorphic to an object of the good uniformizing family at a smooth map `u` of the class
`[ℙ¹]`, for every choice of weights. -/
theorem p1hs_prop_3_10 {d : ℝ} (α : StableMap omS2 3 3 d) (hg : α.dom.arithGenus = 0)
    (hn : α.dom.nodes = ∅) (hcl : P1soClass α.dom α.u) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) :
    ∃ (K : P1hsCen) (R : ℝ) (hR : 0 < R) (z : (p1hsUnif K hR d).O),
      K.C.δ = δ ∧ Nonempty (α.Iso ((p1hsUnif K hR d).obj z).1) := by
  obtain ⟨f⟩ := p1hs_dom_iso hg hn
  obtain ⟨u, hu, hh⟩ := p1g6_exists_smooth_hemi (p1hsW_continuous f)
  obtain ⟨R₀, H⟩ := p1hs_exists_of_hemi f hu (p1hs_class_of_hemi f hcl hu hh) hh δ h0 hmono
  have hR : 0 < |R₀| + 1 := by positivity
  obtain ⟨z, hz⟩ := H _ hR ((le_abs_self R₀).trans_lt (lt_add_one _))
  exact ⟨_, _, hR, z, rfl, hz⟩

/-! ## 4. Countably many charts -/

/-- The smooth maps `S² → S²` of the class `[ℙ¹]`. -/
def P1hsSm : Type := {u : sphere3.S → S2 // ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u ∧ P1soClass sphere3 u}

/-- The continuous maps with values in the open hemispheres of `u`. -/
def p1hsV (u : S2 → S2) : Set C(S2, S2) := {w | ∀ y, w y ∈ ncM_hemi (u y)}

lemma p1hsV_isOpen {u : S2 → S2} (hu : Continuous u) : IsOpen (p1hsV u) := by
  refine isOpen_iff_mem_nhds.2 fun w hw => ?_
  have hc : Continuous fun q : C(S2, S2) × S2 => inner ℝ (u q.2 : E3) (q.1 q.2 : E3) :=
    (continuous_subtype_val.comp (hu.comp continuous_snd)).inner
      (continuous_subtype_val.comp continuous_eval)
  have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := w) (K := (univ : Set S2))
    (P := fun w' y => 0 < inner ℝ (u y : E3) (w' y : E3)) fun y _ =>
      hc.continuousAt.eventually (lt_mem_nhds (hw y))
  exact h.mono fun w' h' y => h' y (mem_univ y)

/-- **A countable family of charts covers the stable maps without nodes**: there are smooth maps
`u_n : S² → S²` of the class `[ℙ¹]` such that for all weights `δ` and every stable map `α` of
class `(3, d)`, of arithmetic genus `0`, without nodes and of the class `[ℙ¹]`, `α` is isomorphic
to an object of the chart of centre `u_n` and radius `m + 1` for some `n`, `m`. -/
theorem p1hs_countable : ∃ u : ℕ → P1hsSm, ∀ (d : ℝ) (α : StableMap omS2 3 3 d),
    α.dom.arithGenus = 0 → α.dom.nodes = ∅ → P1soClass α.dom α.u →
    ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ), ∃ (n m : ℕ)
      (z : (p1hsUnif (p1hsAt (u n).2.1 (u n).2.2 δ h0 hmono) (Nat.cast_add_one_pos (α := ℝ) m)
        d).O), Nonempty (α.Iso ((p1hsUnif (p1hsAt (u n).2.1 (u n).2.2 δ h0 hmono)
          (Nat.cast_add_one_pos (α := ℝ) m) d).obj z).1) := by
  obtain ⟨T, hT, hTu⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun u : P1hsSm => p1hsV u.1) fun u => p1hsV_isOpen u.2.1.continuous
  have hid : (ContinuousMap.id S2 : C(S2, S2)) ∈ ⋃ u : P1hsSm, p1hsV u.1 :=
    mem_iUnion.2 ⟨⟨ncMU, contMDiff_ncMU, p1hs_class_id⟩, fun y =>
      p1hs_hemi_of_dist (by rw [show (ContinuousMap.id S2) y = ncMU y from rfl, dist_self]
                            exact one_pos)⟩
  have hne : T.Nonempty := by
    rw [← hTu] at hid
    obtain ⟨u, hu, -⟩ := mem_iUnion₂.1 hid
    exact ⟨u, hu⟩
  obtain ⟨u, rfl⟩ := hT.exists_eq_range hne
  refine ⟨u, fun d α hg hn hcl δ h0 hmono => ?_⟩
  obtain ⟨f⟩ := p1hs_dom_iso hg hn
  obtain ⟨v, hv, hh⟩ := p1g6_exists_smooth_hemi (p1hsW_continuous f)
  have hw : (⟨p1hsW f, p1hsW_continuous f⟩ : C(S2, S2)) ∈ ⋃ u : P1hsSm, p1hsV u.1 :=
    mem_iUnion.2 ⟨⟨v, hv, p1hs_class_of_hemi f hcl hv hh⟩, hh⟩
  rw [← hTu] at hw
  obtain ⟨_, ⟨n, rfl⟩, hn'⟩ := mem_iUnion₂.1 hw
  obtain ⟨R₀, H⟩ := p1hs_exists_of_hemi f (u n).2.1 (u n).2.2 hn' δ h0 hmono
  obtain ⟨m, hm⟩ := exists_nat_gt R₀
  obtain ⟨z, hz⟩ := H _ (Nat.cast_add_one_pos m) (hm.trans (lt_add_one _))
  exact ⟨n, m, z, hz⟩

end GWMemoir
