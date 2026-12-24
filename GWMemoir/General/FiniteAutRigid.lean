import GWMemoir.General.FiniteAutEquicontinuous

/-!
# Holomorphic self-maps close to the identity

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Definitions 1.2, 1.3 (p. 3).

Let `α ≠ 0` be a holomorphic form on a component `C` with local primitives `P_y`, and let
`h : C → C` be holomorphic and close to the identity.  Then `F(x) = P_r(h(x)) - P_r(x)`, with `r`
close to `x`, does not depend on `r`, so it is a holomorphic function on `C` and hence constant.
If `h` has a fixed point, or if `α` has a zero, the constant is `0`, and `h` is the identity near a
point at which `α` does not vanish, so it is the identity on `C`.

* `exists_star_refinement`: connected neighbourhoods `W q` such that the union of those which
  contain a given point lies in one of the given neighbourhoods.
* **`exists_rigid_cover`**: there are neighbourhoods `W q`, `q ∈ C`, such that a holomorphic
  self-map `h`, with `x`, `h(x)` in a common `W q` for every `x ∈ C`, which fixes `z₀`, is the
  identity on `C`; the same without the condition on `z₀` if `z₀` is a zero of `α`.
-/

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m} {p : X.S} {P : X.S → X.S → ℂ}

/-- **Small connected neighbourhoods**: the union of those which contain a given point lies in one
of the given neighbourhoods. -/
theorem exists_star_refinement {N : X.S → Set X.S} (hN : ∀ q ∈ connectedComponent p, N q ∈ 𝓝 q) :
    ∃ W : X.S → Set X.S, (∀ q ∈ connectedComponent p,
        IsOpen (W q) ∧ IsPreconnected (W q) ∧ q ∈ W q) ∧
      ∀ x ∈ connectedComponent p, ∃ r ∈ connectedComponent p, ∀ q ∈ connectedComponent p,
        x ∈ W q → W q ⊆ N r := by
  have h1 : SecondCountableTopology X.S := ChartedSpace.secondCountable_of_sigmaCompact E2 X.S
  have h2 : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  let _ : MetricSpace X.S := TopologicalSpace.metrizableSpaceMetric X.S
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric
    (isClosed_connectedComponent (x := p)).isCompact
    (c := fun q : connectedComponent p => interior (N q)) (fun q => isOpen_interior)
    fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, mem_interior_iff_mem_nhds.2 (hN y hy)⟩
  refine ⟨fun q => connectedComponentIn (ball q (δ / 2)) q, fun q _ =>
    ⟨isOpen_ball.connectedComponentIn, isPreconnected_connectedComponentIn,
      mem_connectedComponentIn (mem_ball_self (half_pos hδ))⟩, fun x hx => ?_⟩
  obtain ⟨r, hr⟩ := h x hx
  refine ⟨r.1, r.2, fun q _ hxq z hz => interior_subset (hr ?_)⟩
  have h3 := mem_ball.1 (connectedComponentIn_subset _ _ hz)
  have h4 := mem_ball'.1 (connectedComponentIn_subset _ _ hxq)
  rw [mem_ball]
  linarith [dist_triangle z q x]

/-- **Self-maps close to the identity.** -/
theorem exists_rigid_cover (hP : LocalForm X p P)
    (hne : ∀ y ∈ connectedComponent p, ¬ LocConst (P y) y) {z₀ : X.S}
    (hz₀ : z₀ ∈ connectedComponent p) :
    ∃ W : X.S → Set X.S, (∀ q ∈ connectedComponent p, W q ∈ 𝓝 q) ∧
      ∀ h : X.S → X.S, IsCompMap X p h →
        (∀ x ∈ connectedComponent p, ∃ q ∈ connectedComponent p, x ∈ W q ∧ h x ∈ W q) →
        (h z₀ = z₀ ∨ ¬ LocInj (P z₀) z₀) → ∀ x ∈ connectedComponent p, h x = x := by
  classical
  have hCo := p1ut_isOpen_comp X p
  -- the points near `z₀` are not zeros of the form
  have hZ : ∀ᶠ x in 𝓝 z₀, x ≠ z₀ → LocInj (P z₀) x := eventually_nhdsWithin_iff.1
    ((hol_const_or_locInj (hP.hol z₀ hz₀)).resolve_left (hne z₀ hz₀))
  -- a point at which the form does not vanish
  obtain ⟨y₀, hy₀, hinj⟩ : ∃ y₀ ∈ connectedComponent p, LocInj (P y₀) y₀ := by
    have h1 : ∀ᶠ x in 𝓝[≠] z₀, x ∈ connectedComponent p ∧ LocInj (P x) x := by
      refine eventually_nhdsWithin_iff.2 ?_
      filter_upwards [hZ, hCo.mem_nhds hz₀, hP.co z₀ hz₀] with x h1 h2 h3 h4
      obtain ⟨c, hc⟩ := h3.symm
      exact ⟨h2, (h1 h4).congr_add hc⟩
    exact h1.exists
  obtain ⟨J₀, hJ₀, hJi⟩ := hinj
  set J : Set X.S := J₀ ∩ {z | IsPrimAt P y₀ z} with hJ
  have hJn : J ∈ 𝓝 y₀ := inter_mem hJ₀ (hP.co y₀ hy₀)
  obtain ⟨J', hJ'n, hJ'c, hJ'J⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 hJn)
  -- the neighbourhoods on which the primitives are used
  let N : X.S → Set X.S := fun q => ({z | IsPrimAt P q z} ∩ connectedComponent p) ∩
    ((if q = z₀ then {x | x ≠ z₀ → LocInj (P z₀) x} else {z₀}ᶜ) ∩ if q ∈ J' then J else J'ᶜ)
  have hN : ∀ q ∈ connectedComponent p, N q ∈ 𝓝 q := by
    intro q hq
    refine inter_mem (inter_mem (hP.co q hq) (hCo.mem_nhds hq)) (inter_mem ?_ ?_)
    · split_ifs with h
      · rw [h]; exact hZ
      · exact isOpen_compl_singleton.mem_nhds h
    · split_ifs with h
      · exact mem_interior_iff_mem_nhds.1 (hJ'J h)
      · exact hJ'c.isOpen_compl.mem_nhds h
  obtain ⟨W, hW, hstar⟩ := exists_star_refinement hN
  refine ⟨W, fun q hq => (hW q hq).1.mem_nhds (hW q hq).2.2, fun h hh hcl hfix => ?_⟩
  -- the function `F`
  choose! s hsC hs using hstar
  set F : X.S → ℂ := fun x => P (s x) (h x) - P (s x) x with hF
  have hind : ∀ x ∈ connectedComponent p, ∀ q ∈ connectedComponent p, x ∈ W q → h x ∈ W q →
      ∀ r, (∀ z ∈ W q, IsPrimAt P r z) → F x = P r (h x) - P r x := by
    intro x hx q hq h1 h2 r hr
    exact IsPrimAt.sub_const (hW q hq).2.1 (fun z hz => (hs x hx q hq h1 hz).1.1) hr h2 h1
  -- near a point `F` is given by one primitive
  have hloc : ∀ y ∈ connectedComponent p, IsPrimAt P (s y) y ∧ IsPrimAt P (s y) (h y) ∧
      ∀ᶠ x in 𝓝 y, F x = P (s y) (h x) - P (s y) x := by
    intro y hy
    obtain ⟨q, hq, h1, h2⟩ := hcl y hy
    have h3 := hs y hy q hq h1
    refine ⟨(h3 h1).1.1, (h3 h2).1.1, ?_⟩
    filter_upwards [(hW q hq).1.mem_nhds h1, hh.cont.continuousAt.eventually
      ((hW q hq).1.mem_nhds h2), hCo.mem_nhds hy] with x a b c
    exact hind x c q hq a b _ fun z hz => (h3 hz).1.1
  have hFh : ∀ y ∈ connectedComponent p, P1uaHolAt X F y := by
    intro y hy
    obtain ⟨h1, h2, h3⟩ := hloc y hy
    refine ((hh.hol _ _ (h2.hol hP (hh.maps hy))).sub (h1.hol hP hy)).congr ?_
    filter_upwards [h3] with x hx using hx.symm
  have hFc : ∀ y ∈ connectedComponent p, F y = F p := hol_const_on_component hFh
  -- the constant is zero
  have hsz : s z₀ = z₀ ∧ h z₀ ∈ N z₀ := by
    obtain ⟨q, hq, h1, h2⟩ := hcl z₀ hz₀
    have h3 := hs z₀ hz₀ q hq h1
    have h4 : s z₀ = z₀ := by
      by_contra hcon
      have h5 := (h3 h1).2.1
      rw [if_neg hcon] at h5
      exact h5 rfl
    have h6 := h3 h2
    rw [h4] at h6
    exact ⟨h4, h6⟩
  have hzero : F p = 0 := by
    obtain ⟨-, -, h3⟩ := hloc z₀ hz₀
    rw [hsz.1] at h3
    have hfx : h z₀ = z₀ := by
      rcases hfix with h4 | h4
      · exact h4
      · by_contra hcon
        have h5 := hsz.2.2.1
        rw [if_pos rfl] at h5
        obtain ⟨U, hU, hUi⟩ := h5 hcon
        have h6 : LocInj (fun x => P z₀ (h x)) z₀ :=
          ⟨h ⁻¹' U, hh.cont.continuousAt.preimage_mem_nhds hU,
            fun a ha b hb hab => hh.inj (hUi ha hb hab)⟩
        refine h4 (h6.congr_add (c := -F p) ?_)
        filter_upwards [h3, hCo.mem_nhds hz₀] with x h7 h8
        rw [← hFc x h8, h7]; ring
    rw [← hFc z₀ hz₀, h3.self_of_nhds, hfx, sub_self]
  -- near `y₀` the map is the identity
  have hid : ∀ᶠ x in 𝓝 y₀, h x = id x := by
    filter_upwards [hJ'n, hCo.mem_nhds hy₀] with x hxJ hx
    obtain ⟨q, hq, h1, h2⟩ := hcl x hx
    have h3 := hs x hx q hq h1
    have h4 : s x ∈ J' := by
      by_contra hcon
      have h5 := (h3 h1).2.2
      rw [if_neg hcon] at h5
      exact h5 hxJ
    have h6 : W q ⊆ J := fun z hz => by
      have h5 := (h3 hz).2.2
      rwa [if_pos h4] at h5
    have h7 := hind x hx q hq h1 h2 y₀ fun z hz => (h6 hz).2
    rw [hFc x hx, hzero] at h7
    exact hJi (h6 h2).1 (h6 h1).1 (sub_eq_zero.1 h7.symm)
  exact holSelfMap_eqOn hh.toIsHolSelfMap isHolSelfMap_id hy₀ hid

end GWMemoir.General
