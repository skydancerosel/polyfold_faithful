import SFT.Building.DegenerationChange
import SFT.Building.LimitAnglesGlue
import SFT.Building.LimitGlue

/-!
# The necks of degenerating surfaces and of the glued surfaces

H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179, §2.2 and Appendix 5.2.
F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, E. Zehnder, *Compactness results in Symplectic Field Theory*, Geometry & Topology 7 (2003), 799–888, Section 4.5.

By `SFT.Building.DegenerationChange` degenerating surfaces `Y_n → X` are glued surfaces `(S_{c_n}, k_n)` of `X` for given discs `𝒟₁`. This file compares the necks of the degenerating family with the
necks of the glued surfaces.

* **`isoLim_of_lim`**: isomorphisms which preserve the convergence of points away from the nodes map thin necks into thin necks.
* `GluedRep`: the surfaces `Y_n` are glued surfaces, and the convergence of points is the convergence in `X`.
* **`GluedRep.near`**: if `p_n → x` in `X`, then the points of `Y_n` given by `p_n` converge to `x`, or escape into the neck at `x`.
* **`GluedRep.at_zero`**: a neck of `Y_n` is broken if and only if the parameter of the glued surface is zero.
* **`GluedRep.exists_dir`**: the directions of the parameters `c_n`, or the angles at the broken pairs, converge if the ones of the degenerating family do.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

open GWMemoir.General.SmallDiskStructure

variable {ι : Type} {𝒰 : Ultrafilter ι}

/-! ## 1. Isomorphisms which preserve the convergence of points -/

section IsoLimOf

variable {X X' : NodalSurface 0} {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure X'}
  {Y Y' : ι → NodalSurface 0} {Φ : Degeneration 𝒰 𝒟 Y} {Φ' : Degeneration 𝒰 𝒟' Y'}

/-- Discs of a common radius are mapped into the discs of radius `ε`. -/
theorem exists_common_disc (𝒟 : SmallDiskStructure X) (𝒟' : SmallDiskStructure X') (φ₀ : X.Iso X') {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ρ < 1 ∧ ∀ x : General.nodalPts X, ∀ q ∈ 𝒟.disk x ρ, φ₀.φ q ∈ 𝒟'.disk (imgNode φ₀ x) ε := by
  have := (finite_nodalPts X).to_subtype
  have := Fintype.ofFinite (General.nodalPts X)
  have h1 : ∀ x : General.nodalPts X, ∃ ρ > 0, ρ < 1 ∧ 𝒟.disk x ρ ⊆ φ₀.φ ⁻¹' 𝒟'.disk (imgNode φ₀ x) ε := fun x =>
    General.exists_disk_subset 𝒟 (φ₀.φ.continuous.continuousAt.preimage_mem_nhds ((𝒟'.isOpen_disk _ _).mem_nhds (𝒟'.self_mem_disk (imgNode φ₀ x) hε)))
  choose ρ h2 h3 h4 using h1
  rcases isEmpty_or_nonempty (General.nodalPts X) with h0 | h0
  · exact ⟨1 / 2, by norm_num, by norm_num, fun x => h0.elim x⟩
  · obtain ⟨x, hx⟩ := Finite.exists_min ρ
    exact ⟨ρ x, h2 x, h3 x, fun y q hq => h4 y ⟨hq.1, hq.2.trans_le (hx y)⟩⟩

variable {φ : ∀ n, (Y n).Iso (Y' n)} {φ₀ : X.Iso X'}

/-- **Isomorphisms which preserve the convergence of points map thin necks into thin necks.** -/
theorem isoLim_of_lim (h1 : ∀ t q, Φ.Lim t q → Φ'.Lim (fun n => (φ n).φ (t n)) (φ₀.φ q)) (h2 : ∀ t q, Φ'.Lim (fun n => (φ n).φ (t n)) (φ₀.φ q) → Φ.Lim t q) :
    IsoLim Φ Φ' φ φ₀ := by
  have hneck : ∀ ε > 0, ε ≤ 1 → ∃ ρ > 0, ρ < 1 ∧ ∀ x : General.nodalPts X, ∀ᶠ n in 𝒰, MapsTo (φ n).φ (Φ.neckNbhd x ρ n) (Φ'.neckNbhd (imgNode φ₀ x) ε n) := fun ε hε hε1 => by
    obtain ⟨ρ₀, hρ₀, hρ₀1, h3⟩ := exists_common_disc 𝒟 𝒟' φ₀ hε
    have hρ : ρ₀ / 2 < ρ₀ := half_lt_self hρ₀
    -- thin necks are mapped into the union of the necks of width `ε`
    have k1 : ∀ x, ∀ᶠ n in 𝒰, ∀ t ∈ Φ.neckNbhd x (ρ₀ / 2) n, ∃ x', (φ n).φ t ∈ Φ'.neckNbhd x' ε n := fun x => eventually_forall_of_section fun t ht => by
      by_contra hcon
      have hcon' := Ultrafilter.eventually_not.2 hcon
      rcases Φ'.lim_or_esc' fun n => (φ n).φ (t n) with ⟨q', hq'⟩ | ⟨x', hx'⟩
      · obtain ⟨q, rfl⟩ := φ₀.φ.surjective q'
        have h5 := h2 _ _ hq'
        rcases Φ.esc_or_lim_of_mem_neckNbhd (by linarith) ht with h4 | ⟨y, z, hz0, hz, h4⟩
        · exact Φ.not_esc h5 x h4
        · have h6 := h3 y _ (𝒟.pt_mem_disk (hz.trans (by linarith)) (hz.trans_lt hρ))
          rw [← Φ.lim_unique h5 h4] at h6
          obtain ⟨n, k1, k2⟩ := (hcon'.and (Φ'.mem_neckNbhd_of_lim hq' hε1 h6)).exists
          exact k1 ⟨_, k2⟩
      · obtain ⟨n, k1, k2⟩ := (hcon'.and (Φ'.mem_neckNbhd_of_esc hx' hε)).exists
        exact k1 ⟨x', k2⟩
    refine ⟨ρ₀ / 2, half_pos hρ₀, by linarith, fun x => ?_⟩
    set z : ℂ := ((ρ₀ / 4 : ℝ) : ℂ) with hz
    have hzn : ‖z‖ = ρ₀ / 4 := by rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by rw [hzn]; positivity)
    have hz1 : ‖z‖ ≤ 1 := by rw [hzn]; linarith
    have hL := Φ.lim_W x z hz0 hz1 _ tendsto_const_nhds
    have hmem := Φ.mem_neckNbhd_of_lim hL (ρ := ρ₀ / 2) (by linarith) (𝒟.pt_mem_disk hz1 (by rw [hzn]; linarith))
    have hmem' := Φ'.mem_neckNbhd_of_lim (h1 _ _ hL) hε1 (h3 x _ (𝒟.pt_mem_disk hz1 (by rw [hzn]; linarith)))
    have := (finite_nodalPts X').to_subtype
    have ho := eventually_all.2 fun y => Φ'.isOpen_neckNbhd y ε
    have hd := eventually_all.2 fun y => Φ'.W_disjoint (imgNode φ₀ x) y
    have hp := Φ'.neckNbhd_partner (partner (imgNode φ₀ x))
    filter_upwards [k1 x, Φ.isPreconnected_neckNbhd x (half_pos hρ₀) (by linarith), hmem, hmem', ho, hd, hp] with n k1 k2 k3 k4 k5 k6 k7
    have himg := k2.image (φ n).φ (φ n).φ.continuous.continuousOn
    set B : Set (General.nodalPts X') := {y | ¬ Φ'.neckNbhd y ε n ⊆ Φ'.neckNbhd (imgNode φ₀ x) ε n} with hB
    have h3 := himg.subset_left_of_subset_union (k5 (imgNode φ₀ x)) (isOpen_biUnion (s := B) fun y _ => k5 y) (by
      rw [Set.disjoint_iUnion₂_right]
      intro y hy
      refine Set.disjoint_left.2 fun t ht ht' => hy ?_
      rcases k6 y t ht.1 ht'.1 with rfl | ⟨rfl, h0⟩
      · exact le_rfl
      · have := k7 (by rwa [Φ'.c_partner]) ε
        rwa [partner_partner] at this) (by
      rintro - ⟨t, ht, rfl⟩
      obtain ⟨y, hy⟩ := k1 t ht
      by_cases hyB : y ∈ B
      · exact Or.inr (mem_iUnion₂.2 ⟨y, hyB, hy⟩)
      · exact Or.inl (not_not.1 hyB hy)) ⟨_, mem_image_of_mem _ k3, k4⟩
    exact fun t ht => h3 (mem_image_of_mem _ ht)
  refine ⟨fun t x ht => ?_, fun ε hε hε1 => ?_⟩
  · rcases ht with ht | ⟨hx, ht⟩
    · exact Or.inl (h1 t x ht)
    · have key : ∀ ε > 0, ε ≤ 1 → ∀ᶠ n in 𝒰, (φ n).φ (t n) ∈ Φ'.neckNbhd (imgNode φ₀ ⟨x, hx⟩) ε n := fun ε hε hε1 => by
        obtain ⟨ρ, hρ, -, h4⟩ := hneck ε hε hε1
        filter_upwards [h4 ⟨x, hx⟩, Φ.mem_neckNbhd_of_esc (x := ⟨x, hx⟩) ht hρ] with n k1 k2 using k1 k2
      refine Or.inr ⟨(imgNode φ₀ ⟨x, hx⟩).2, (key 1 one_pos le_rfl).mono fun n h => h.1, ?_, ?_⟩
      · refine Metric.tendsto_nhds.2 fun ε hε => ?_
        filter_upwards [key (min ε 1) (lt_min hε one_pos) (min_le_right _ _)] with n h
        rw [dist_zero_right]; exact h.2.1.trans_le (min_le_left _ _)
      · refine Metric.tendsto_nhds.2 fun ε hε => ?_
        filter_upwards [key (min ε 1) (lt_min hε one_pos) (min_le_right _ _)] with n h
        rw [dist_zero_right]; exact h.2.2.trans_le (min_le_left _ _)
  · obtain ⟨ρ, hρ, hρ1, h4⟩ := hneck ε hε hε1
    exact ⟨ρ, hρ, hρ1, fun x => ⟨imgNode φ₀ x, rfl, h4 x⟩⟩

end IsoLimOf

/-! ## 2. Degenerating surfaces which are glued surfaces -/

variable {X : NodalSurface 0} {𝒟 𝒟₁ : SmallDiskStructure X} {Y : ι → NodalSurface 0} {Φ : Degeneration 𝒰 𝒟 Y}
  {cc : ι → PlumbingPar X} {kk : ι → AlmostComplexStructure E2 X.S} {ψ : ∀ n, 𝒟₁.Glued (cc n) → (Y n).S}

/-- **The surfaces `Y_n` are the glued surfaces `(S_{c_n}, k_n)`**, by the maps `ψ_n`, and the convergence of points is the convergence in `X`. -/
structure GluedRep (Φ : Degeneration 𝒰 𝒟 Y) (𝒟₁ : SmallDiskStructure X) (cc : ι → PlumbingPar X) (kk : ι → AlmostComplexStructure E2 X.S) (ψ : ∀ n, 𝒟₁.Glued (cc n) → (Y n).S) : Prop where
  c_lim : Tendsto cc 𝒰 (𝓝 0)
  k_lim : Tendsto kk 𝒰 (𝓝 X.j)
  iso : ∀ᶠ n in 𝒰, ∃ (h : 𝒟₁.AgreesOn (kk n)) (e : (𝒟₁.glueC (cc n) (kk n) h).Iso (Y n)), ∀ p, e.φ p = ψ n p
  lift : ∀ t q, Φ.Lim t q → ∃ p : ι → X.S, Tendsto p 𝒰 (𝓝 q) ∧ ∀ᶠ n in 𝒰, t n = ψ n (𝒟₁.proj (cc n) (p n))
  lim : ∀ (p : ι → X.S) (q : X.S), q ∉ General.nodalPts X → Tendsto p 𝒰 (𝓝 q) → Φ.Lim (fun n => ψ n (𝒟₁.proj (cc n) (p n))) q

namespace GluedRep

/-- The projection to the glued surface with parameters `0`. -/
def e₀ (𝒟₁ : SmallDiskStructure X) : X.Iso (𝒟₁.glueC (0 : PlumbingPar X) X.j agreesOn_j) := glueZeroIso (X := X) (𝒟 := 𝒟₁) (k := X.j) agreesOn_j

theorem e₀_symm (q : X.S) : (e₀ 𝒟₁).symm.φ (𝒟₁.proj 0 q) = q := (e₀ 𝒟₁).φ.symm_apply_apply q

theorem imgNode_e₀ (ξ : General.nodalPts (𝒟₁.glueC (0 : PlumbingPar X) X.j agreesOn_j)) : imgNode (e₀ 𝒟₁).symm ξ = unglued agreesOn_j ξ := Subtype.ext (by
  change (e₀ 𝒟₁).symm.φ ξ.1 = _
  rw [← proj_unglued agreesOn_j ξ, e₀_symm])

variable (R : GluedRep Φ 𝒟₁ cc kk ψ)

/-- The surfaces are isomorphic to the glued surfaces for these `n`. -/
def Good (Y : ι → NodalSurface 0) (𝒟₁ : SmallDiskStructure X) (cc : ι → PlumbingPar X) (kk : ι → AlmostComplexStructure E2 X.S) (ψ : ∀ n, 𝒟₁.Glued (cc n) → (Y n).S) (n : ι) : Prop :=
  ∃ (h : 𝒟₁.AgreesOn (kk n)) (e : (𝒟₁.glueC (cc n) (kk n) h).Iso (Y n)), ∀ p, e.φ p = ψ n p

include R in
/-- The degeneration of the glued surfaces, and the isomorphisms with the `Y_n`. -/
theorem exists_isoLim : ∃ (hG : ∀ᶠ n in 𝒰, Good Y 𝒟₁ cc kk ψ n) (Φ' : Degeneration (subUltra 𝒰 hG) (halfDiscs (𝒟 := 𝒟₁) (c := 0) (k := X.j) agreesOn_j)
      (fun n : {n // Good Y 𝒟₁ cc kk ψ n} => 𝒟₁.glueC (cc n.1) (kk n.1) n.2.choose)),
      (∀ t ζ, Φ'.Lim t ζ ↔ GluedLim 𝒟₁ (subUltra 𝒰 hG) 0 (fun n => cc n.1) t ζ) ∧ (∀ ξ n, Φ'.c ξ n = 4 * (cc n.1).at' (unglued agreesOn_j ξ)) ∧
      (∀ ξ n, Φ'.W ξ n = 𝒟₁.halfChart (cc n.1) (unglued agreesOn_j ξ)) ∧
      IsoLim Φ' (Φ.restrict hG) (fun n => n.2.choose_spec.choose) (e₀ 𝒟₁).symm := by
  have hG : ∀ᶠ n in 𝒰, Good Y 𝒟₁ cc kk ψ n := R.iso
  obtain ⟨Φ', h1, h2, h3⟩ := exists_gluedDegeneration (𝒰 := subUltra 𝒰 hG) (X := X) (𝒟 := 𝒟₁) (c := (0 : PlumbingPar X)) (cc := fun n => cc n.1) (k := X.j) (kk := fun n => kk n.1)
    agreesOn_j (fun n => n.2.choose) ((tendsto_sub hG).2 R.c_lim) (chartsConverge_of_tendsto ((tendsto_sub hG).2 R.k_lim))
  have hψ : ∀ (n : {n // Good Y 𝒟₁ cc kk ψ n}) p, n.2.choose_spec.choose.φ p = ψ n.1 p := fun n => n.2.choose_spec.choose_spec
  refine ⟨hG, Φ', h1, h2, h3, isoLim_of_lim (fun t ζ ht => ?_) fun t ζ ht => ?_⟩
  · obtain ⟨q, hq, hn, rfl, p, hp, h4⟩ := (h1 t ζ).1 ht
    rw [e₀_symm]
    have h5 := R.lim (extAll (T := fun _ => X.S) p) q hn ((tendsto_sub hG).1 (hp.congr fun n => (extAll_val (T := fun _ => X.S) p n).symm))
    refine Φ.lim_congr h5 ((eventually_sub hG).1 (h4.mono fun n hn => ?_))
    refine Eq.trans ?_ (extAll_val (T := fun n => (Y n).S) (fun n : {n // Good Y 𝒟₁ cc kk ψ n} => n.2.choose_spec.choose.φ (t n)) n).symm
    rw [hψ, hn, extAll_val (T := fun _ => X.S)]
  · obtain ⟨q, rfl⟩ := (e₀ 𝒟₁).φ.surjective ζ
    have ht' : Φ.Lim (extAll fun n : {n // Good Y 𝒟₁ cc kk ψ n} => n.2.choose_spec.choose.φ (t n)) q := by
      have e : (e₀ 𝒟₁).symm.φ ((e₀ 𝒟₁).φ q) = q := (e₀ 𝒟₁).φ.symm_apply_apply q
      exact (congrArg ((Φ.restrict hG).Lim _) e).mp ht
    obtain ⟨p, hp, h4⟩ := R.lift _ _ ht'
    refine (h1 _ _).2 ⟨q, fun x hx => absurd rfl hx, Φ.lim_notMem ht', rfl, fun n => p n.1, (tendsto_sub hG).2 hp, ?_⟩
    filter_upwards [(eventually_sub hG).2 h4] with n hn
    rw [extAll_val (T := fun n => (Y n).S), ← hψ] at hn
    exact n.2.choose_spec.choose.φ.injective hn

include R in
/-- **Points with convergent lifts** converge, or escape into the neck. -/
theorem near {p : ι → X.S} {q : X.S} (hp : Tendsto p 𝒰 (𝓝 q)) (hd : ∀ᶠ n in 𝒰, p n ∈ 𝒟₁.dom (cc n))
    (hn : ∀ y : General.nodalPts X, q = y.1 → Tendsto (fun n => (cc n).at' y / 𝒟₁.chart y (p n)) 𝒰 (𝓝 0)) : Near Φ (fun n => ψ n (𝒟₁.proj (cc n) (p n))) q := by
  by_cases hq : q ∈ General.nodalPts X
  swap
  · exact Or.inl (R.lim p q hq hp)
  obtain ⟨hG, Φ', h1, h2, h3, H⟩ := R.exists_isoLim
  have h4 : IsLift (subUltra 𝒰 hG) 𝒟₁ 0 (fun n => cc n.1) (fun n => 𝒟₁.proj (cc n.1) (p n.1)) (𝒟₁.proj 0 q) q fun n => p n.1 :=
    ⟨fun x hx => absurd rfl hx, rfl, (tendsto_sub hG).2 hp, (eventually_sub hG).2 hd, Eventually.of_forall fun _ => rfl, fun y hy => ⟨rfl, (tendsto_sub hG).2 (hn y hy)⟩⟩
  have h5 := H.near _ _ (h4.near Φ' h1 h2 h3)
  rw [e₀_symm] at h5
  obtain ⟨k1, k2, k3⟩ := Near.esc' (x := ⟨q, hq⟩) h5
  have hψ : ∀ (n : {n // Good Y 𝒟₁ cc kk ψ n}) p, n.2.choose_spec.choose.φ p = ψ n.1 p := fun n => n.2.choose_spec.choose_spec
  simp only [hψ] at k1 k2 k3
  exact Or.inr ⟨hq, (eventually_sub hG).1 k1, (tendsto_sub hG).1 k2, (tendsto_sub hG).1 k3⟩

include R in
/-- **Broken necks.** -/
theorem at_zero (x : General.nodalPts X) : ∀ᶠ n in 𝒰, (Φ.c x n = 0 ↔ (cc n).at' x = 0) ∧ ((cc n).at' x = 0 → ψ n (𝒟₁.proj (cc n) x.1) = (Φ.W x n).symm 0) := by
  obtain ⟨hG, Φ', h1, h2, h3, H⟩ := R.exists_isoLim
  obtain ⟨ξ, rfl⟩ := exists_unglued_eq (𝒟 := 𝒟₁) (c := (0 : PlumbingPar X)) (k := X.j) agreesOn_j (x := x) rfl
  have hψ : ∀ (n : {n // Good Y 𝒟₁ cc kk ψ n}) p, n.2.choose_spec.choose.φ p = ψ n.1 p := fun n => n.2.choose_spec.choose_spec
  by_cases hc : ∀ᶠ n in subUltra 𝒰 hG, Φ'.c ξ n = 0
  · have h4 := H.broken ξ hc
    rw [imgNode_e₀] at h4
    refine (eventually_sub hG).1 ?_
    filter_upwards [hc, h4] with n a ⟨b, c⟩
    rw [h2] at a
    refine ⟨iff_of_true b ((mul_eq_zero.1 a).resolve_left (by norm_num)), fun _ => ?_⟩
    rw [hψ, h3, halfChart_symm, zero_div, pt_zero] at c
    exact c
  · have hc := Ultrafilter.eventually_not.2 hc
    have h4 := H.unbroken ξ hc
    rw [imgNode_e₀] at h4
    refine (eventually_sub hG).1 ?_
    filter_upwards [hc, h4] with n a b
    rw [h2] at a
    have a' : (cc n.1).at' (unglued agreesOn_j ξ) ≠ 0 := fun h => a (by rw [h, mul_zero])
    exact ⟨iff_of_false b a', fun h => absurd h a'⟩

/-! ## 3. Directions -/

/-- `z / |z|`. -/
def unit (z : ℂ) : ℂ := z / ‖z‖

theorem norm_unit {z : ℂ} (hz : z ≠ 0) : ‖unit z‖ = 1 := by
  rw [unit, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)]

theorem tendsto_unit {f : ι → ℂ} {z : ℂ} (hz : z ≠ 0) (h : Tendsto f 𝒰 (𝓝 z)) : Tendsto (fun n => unit (f n)) 𝒰 (𝓝 (unit z)) :=
  h.div ((Complex.continuous_ofReal.tendsto _).comp h.norm) (by exact_mod_cast norm_ne_zero_iff.2 hz)

theorem eq_norm_mul_unit {z w : ℂ} {t : ℝ} (ht : 0 ≤ t) (hw : w ≠ 0) (h : z = t * w) : z = ‖z‖ * unit w := by
  have h1 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw
  rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, unit]
  push_cast
  field_simp

theorem dir_change {p p' q d : ℂ} (hq : q ≠ 0) (hd : d ≠ 0) (h : p' = 4 * q * p) : (∃ r : ℝ, 0 < r ∧ p' = r * d) ↔ ∃ r : ℝ, 0 < r ∧ p = r * unit (d / q) := by
  have hn : 0 < ‖d / q‖ := norm_pos_iff.2 (div_ne_zero hd hq)
  have hn' : (‖d / q‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  constructor
  · rintro ⟨r, hr, h1⟩
    refine ⟨r / 4 * ‖d / q‖, by positivity, ?_⟩
    have h2 : p = r * d / (4 * q) := by rw [← h1, h]; field_simp
    rw [h2, unit]; push_cast; field_simp
  · rintro ⟨r, hr, h1⟩
    refine ⟨4 * r / ‖d / q‖, by positivity, ?_⟩
    rw [h, h1, unit]; push_cast; field_simp

/-- The derivative of a function which is holomorphic in a coordinate. -/
theorem mfderiv_of_hol {F : X.S → ℂ} {G : ℂ → ℂ} {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ) {x : X.S} (hx : x ∈ φ.source) (hG : DifferentiableAt ℂ G (φ x))
    (h : F =ᶠ[𝓝 x] G ∘ φ) (v : E2) : (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) F x v) = deriv G (φ x) * X.areaMD φ x v := by
  have h1 := (hG.hasDerivAt.hasFDerivAt).restrictScalars ℝ
  have h3 := h1.hasMFDerivAt.comp x ((hφ.smooth x hx).mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 := (h3.congr_of_eventuallyEq h).mfderiv
  refine (congrArg (fun T : E2 →L[ℝ] ℂ => T v) h4).trans ?_
  exact (smul_eq_mul _ _).trans (mul_comm _ _)

theorem pt_chart_near (x : General.nodalPts X) : ∀ᶠ p in 𝓝 x.1, 𝒟₁.pt x (𝒟₁.chart x p) = p := by
  filter_upwards [(𝒟₁.isOpen_disk x 1).mem_nhds (𝒟₁.self_mem_disk x one_pos)] with p hp
  exact SmallDiskStructure.pt_chart hp.1

/-- The factor between the coordinates of the two discs at a nodal point. -/
def fac (𝒟 𝒟₁ : SmallDiskStructure X) (ξ : General.nodalPts (𝒟₁.glueC (0 : PlumbingPar X) X.j agreesOn_j)) : ℂ :=
  deriv (readLim (halfDiscs (𝒟 := 𝒟₁) (c := 0) (k := X.j) agreesOn_j) 𝒟 (e₀ 𝒟₁).symm ξ) 0

/-- The coordinates of two discs at a nodal point, in first order. -/
theorem areaMD_change (ξ : General.nodalPts (𝒟₁.glueC (0 : PlumbingPar X) X.j agreesOn_j)) (v : E2) :
    X.areaMD (𝒟.chart (unglued agreesOn_j ξ)) (unglued agreesOn_j ξ).1 v = 2 * fac 𝒟 𝒟₁ ξ * X.areaMD (𝒟₁.chart (unglued agreesOn_j ξ)) (unglued agreesOn_j ξ).1 v := by
  set x := unglued agreesOn_j ξ with hx
  obtain ⟨r, hr, -, h1⟩ := exists_disc_radius (halfDiscs (𝒟 := 𝒟₁) (c := 0) (k := X.j) agreesOn_j) 𝒟 (e₀ 𝒟₁).symm ξ
  have h2 := differentiableAt_readLim (e₀ 𝒟₁).symm ξ (w := 0) (by simp) (h1 0 (by simpa using hr.le))
  have h3 : HasDerivAt (fun w : ℂ => 2 * w) 2 (𝒟₁.chart x x.1) := by simpa using (hasDerivAt_id (𝒟₁.chart x x.1)).const_mul (2 : ℂ)
  have h5 : (2 : ℂ) * 𝒟₁.chart x x.1 = 0 := by rw [𝒟₁.zero, mul_zero]
  have h6 := h2.hasDerivAt
  rw [← h5] at h6
  have h7 := h6.comp (𝒟₁.chart x x.1) h3
  refine (mfderiv_of_hol (𝒟₁.hol x) (𝒟₁.mem x) h7.differentiableAt ?_ v).trans ?_
  · filter_upwards [pt_chart_near (𝒟₁ := 𝒟₁) x] with p hp
    simp only [comp_apply, readLim]
    rw [halfDiscs_pt, mul_div_cancel_left₀ _ (two_ne_zero' ℂ), ← hx, hp, e₀_symm, imgNode_e₀]
  · rw [h7.deriv, h5, fac]; ring

/-- The coordinates of a broken neck, in first order. -/
theorem areaMD_neck {n : ι} {h : 𝒟₁.AgreesOn (kk n)} {e : (𝒟₁.glueC (cc n) (kk n) h).Iso (Y n)} (he : ∀ p, e.φ p = ψ n p) {x : General.nodalPts X} (h0 : (cc n).at' x = 0)
    {W : OpenPartialHomeomorph (Y n).S ℂ} (hW : P1soHolChart (Y n) W) (hx : ψ n (𝒟₁.proj (cc n) x.1) ∈ W.source) (v : E2) :
    (Y n).areaMD W (ψ n (𝒟₁.proj (cc n) x.1)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψ n) (𝒟₁.proj (cc n) x.1) ((𝒟₁.plumb (cc n)).dproj x.1 v)) =
      2 * deriv (fun w => W (ψ n ((𝒟₁.halfChart (cc n) x).symm w))) 0 * X.areaMD (𝒟₁.chart x) x.1 v := by
  have hψ : ψ n = e.φ := funext fun p => (he p).symm
  have hd : x.1 ∈ 𝒟₁.dom (cc n) := (nodal_mem_dom_iff x).2 h0
  have k1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (𝒟₁.proj (cc n)) x.1 := GluingRel.mdifferentiableAt_proj (G := 𝒟₁.plumb (cc n)) hd
  have k2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψ n) (𝒟₁.proj (cc n) x.1) := by rw [hψ]; exact e.mdifferentiableAt _
  have k3 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) W (ψ n (𝒟₁.proj (cc n) x.1)) := (hW.smooth _ hx).mdifferentiableAt (by simp)
  have k4 := (HasMFDerivAt.comp x.1 (f := ψ n ∘ 𝒟₁.proj (cc n)) k3.hasMFDerivAt (k2.hasMFDerivAt.comp x.1 k1.hasMFDerivAt)).mfderiv
  refine (congrArg (fun T : E2 →L[ℝ] ℂ => T v) k4).symm.trans ?_
  have m0 : (0 : ℂ) ∈ (𝒟₁.halfChart (cc n) x).target := (mem_halfChart_target x 0).2 ⟨by simp, Or.inl (by rw [h0, mul_zero])⟩
  have hs : (𝒟₁.halfChart (cc n) x).symm 0 = 𝒟₁.proj (cc n) x.1 := by rw [halfChart_symm, zero_div, pt_zero]
  have hol : P1soHolChart (𝒟₁.glueC (cc n) (kk n) h) (𝒟₁.halfChart (cc n) x) :=
    scaleChart_hol (Z := 𝒟₁.glueC (cc n) (kk n) h) half_ne (P1soHolChart_restrOpen (annulusChart_hol h) _)
  have h2 : DifferentiableAt ℂ (fun w => W (ψ n ((𝒟₁.halfChart (cc n) x).symm w))) 0 := by
    have := transition_differentiableAt hol hW e m0 (by rw [hs, he]; exact hx)
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun w => by simp only [hψ])
  have h3 : HasDerivAt (fun w : ℂ => 2 * w) 2 (𝒟₁.chart x x.1) := by simpa using (hasDerivAt_id (𝒟₁.chart x x.1)).const_mul (2 : ℂ)
  have h5 : (2 : ℂ) * 𝒟₁.chart x x.1 = 0 := by rw [𝒟₁.zero, mul_zero]
  have h6 := h2.hasDerivAt
  rw [← h5] at h6
  have h7 := h6.comp (𝒟₁.chart x x.1) h3
  refine (mfderiv_of_hol (𝒟₁.hol x) (𝒟₁.mem x) h7.differentiableAt ?_ v).trans ?_
  · filter_upwards [pt_chart_near (𝒟₁ := 𝒟₁) x] with p hp
    simp only [comp_apply]
    rw [halfChart_symm, mul_div_cancel_left₀ _ (two_ne_zero' ℂ), hp]
  · rw [h7.deriv, h5]; ring

variable (R : GluedRep Φ 𝒟₁ cc kk ψ)

include R in
/-- **The directions of the necks.** Let `d_n → d₀` be the directions of the parameters of the necks of the degenerating family at `x`, for broken necks the angles `A_n`, and let `d₀` give the
angle `A₀`. Then the same holds for the parameters `c_n` of the glued surfaces and the discs `𝒟₁`. -/
theorem exists_dir (x : General.nodalPts X) {d : ι → ℂ} {d₀ : ℂ} (hd1 : ∀ n, ‖d n‖ = 1) (hd : Tendsto d 𝒰 (𝓝 d₀)) (hc : ∀ᶠ n in 𝒰, Φ.c x n = ‖Φ.c x n‖ * d n)
    {A₀ : Set (E2 × E2)} (hA₀ : ∀ w, w ∈ A₀ ↔ ∃ r : ℝ, 0 < r ∧ dProd (𝒟.chart x) (𝒟.chart (partner x)) x.1 (partner x).1 w = r * d₀) {An : ∀ _ : ι, Set (E2 × E2)}
    (hA : ∀ᶠ n in 𝒰, Φ.c x n = 0 → ∀ w, w ∈ An n ↔ ∃ r : ℝ, 0 < r ∧ dProd (Φ.W x n) (Φ.W (partner x) n) ((Φ.W x n).symm 0) ((Φ.W (partner x) n).symm 0) w = r * d n) :
    ∃ (d' : ι → ℂ) (d₀' : ℂ), ‖d₀'‖ = 1 ∧ (∀ᶠ n in 𝒰, ‖d' n‖ = 1) ∧ Tendsto d' 𝒰 (𝓝 d₀') ∧ (∀ᶠ n in 𝒰, (cc n).at' x = ‖(cc n).at' x‖ * d' n) ∧
      (∀ w, w ∈ A₀ ↔ ∃ r : ℝ, 0 < r ∧ dProd (𝒟₁.chart x) (𝒟₁.chart (partner x)) x.1 (partner x).1 w = r * d₀') ∧
      ∀ᶠ n in 𝒰, (cc n).at' x = 0 → ∀ v : E2 × E2,
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψ n) (𝒟₁.proj (cc n) x.1) ((𝒟₁.plumb (cc n)).dproj x.1 v.1),
          mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψ n) (𝒟₁.proj (cc n) (partner x).1) ((𝒟₁.plumb (cc n)).dproj (partner x).1 v.2)) ∈ An n ↔
          ∃ r : ℝ, 0 < r ∧ dProd (𝒟₁.chart x) (𝒟₁.chart (partner x)) x.1 (partner x).1 v = r * d' n := by
  obtain ⟨hG, Φ', h1, h2, h3, H⟩ := R.exists_isoLim
  obtain ⟨ξ, rfl⟩ := exists_unglued_eq (𝒟 := 𝒟₁) (c := (0 : PlumbingPar X)) (k := X.j) agreesOn_j (x := x) rfl
  have hp : unglued agreesOn_j (partner ξ) = partner (unglued agreesOn_j ξ) := unglued_partner agreesOn_j ξ
  have hψ : ∀ (n : {n // Good Y 𝒟₁ cc kk ψ n}) p, n.2.choose_spec.choose.φ p = ψ n.1 p := fun n => n.2.choose_spec.choose_spec
  set x := unglued agreesOn_j ξ with hx
  set D : ℂ := fac 𝒟 𝒟₁ ξ * fac 𝒟 𝒟₁ (partner ξ) with hD
  have hD0 : D ≠ 0 := mul_ne_zero (deriv_readLim_ne _ _) (deriv_readLim_ne _ _)
  have hd₀ : ‖d₀‖ = 1 := tendsto_nhds_unique hd.norm (tendsto_const_nhds.congr fun n => (hd1 n).symm)
  have hne : ∀ {z : ℂ}, ‖z‖ = 1 → z ≠ 0 := fun h => norm_pos_iff.1 (h ▸ one_pos)
  -- the factors `q_n → D`
  obtain ⟨q, hq, hq1, hq2⟩ : ∃ q : ι → ℂ, Tendsto q 𝒰 (𝓝 D) ∧ (∀ᶠ n in 𝒰, ∃ t : ℝ, 0 ≤ t ∧ (cc n).at' x = t * (d n / q n)) ∧
      ∀ᶠ n in 𝒰, (cc n).at' x = 0 → ∀ v : E2 × E2, dProd (Φ.W x n) (Φ.W (partner x) n) ((Φ.W x n).symm 0) ((Φ.W (partner x) n).symm 0)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψ n) (𝒟₁.proj (cc n) x.1) ((𝒟₁.plumb (cc n)).dproj x.1 v.1),
          mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψ n) (𝒟₁.proj (cc n) (partner x).1) ((𝒟₁.plumb (cc n)).dproj (partner x).1 v.2)) =
          4 * q n * dProd (𝒟₁.chart x) (𝒟₁.chart (partner x)) x.1 (partner x).1 v := by
    by_cases hc0 : ∀ᶠ n in 𝒰, (cc n).at' x = 0
    · -- the broken necks
      have hc' : ∀ ζ, unglued agreesOn_j ζ = x ∨ unglued agreesOn_j ζ = partner x → ∀ᶠ n in subUltra 𝒰 hG, Φ'.c ζ n = 0 := fun ζ hζ => by
        filter_upwards [(eventually_sub hG).2 hc0] with n hn
        rw [h2]
        rcases hζ with hζ | hζ <;> rw [hζ]
        · rw [hn, mul_zero]
        · rw [(cc n.1).at_partner, hn, mul_zero]
      have t1 := (H.tendsto_deriv ξ (hc' ξ (Or.inl rfl))).mul (H.tendsto_deriv (partner ξ) (hc' _ (Or.inr hp)))
      let q : ι → ℂ := fun n => deriv (fun w => Φ.W x n (ψ n ((𝒟₁.halfChart (cc n) x).symm w))) 0 * deriv (fun w => Φ.W (partner x) n (ψ n ((𝒟₁.halfChart (cc n) (partner x)).symm w))) 0
      refine ⟨q, (tendsto_sub hG).1 (t1.congr fun n => ?_), hc0.mono fun n hn => ⟨0, le_rfl, by rw [hn]; simp⟩, ?_⟩
      · refine congrArg₂ (fun f g : ℂ → ℂ => deriv f 0 * deriv g 0) (funext fun w => ?_) (funext fun w => ?_)
        · simp only [readSeq, hψ, h3, imgNode_e₀]; rfl
        · simp only [readSeq, hψ, h3, imgNode_e₀, hp]; rfl
      · filter_upwards [R.at_zero x, R.at_zero (partner x), hG, Φ.W_hol x, Φ.W_hol (partner x), Φ.W_target x, Φ.W_target (partner x)] with n a1 a2 a3 a4 a5 a6 a7 h0 v
        obtain ⟨hk, e, he⟩ := a3
        have h0' : (cc n).at' (partner x) = 0 := by rw [(cc n).at_partner]; exact h0
        have b1 := a1.2 h0
        have b2 := a2.2 h0'
        have m1 : ψ n (𝒟₁.proj (cc n) x.1) ∈ (Φ.W x n).source := by rw [b1]; exact (Φ.W x n).map_target ((a6 0).2 ⟨by simp, Or.inl (a1.1.2 h0)⟩)
        have m2 : ψ n (𝒟₁.proj (cc n) (partner x).1) ∈ (Φ.W (partner x) n).source := by rw [b2]; exact (Φ.W (partner x) n).map_target ((a7 0).2 ⟨by simp, Or.inl (a2.1.2 h0')⟩)
        have c1 := areaMD_neck he h0 a4 m1 v.1
        have c2 := areaMD_neck he h0' a5 m2 v.2
        rw [← b1, ← b2]
        refine (congrArg₂ (· * ·) c1 c2).trans ?_
        simp only [q, dProd]; ring
    · -- the glued necks
      have hc0 := Ultrafilter.eventually_not.2 hc0
      have hc' : ∀ᶠ n in subUltra 𝒰 hG, Φ'.c ξ n ≠ 0 := by
        filter_upwards [(eventually_sub hG).2 hc0] with n hn
        rw [h2]; exact mul_ne_zero (by norm_num) hn
      have t1 := H.tendsto_ratio ξ hc'
      have t2 : Tendsto (fun n => Φ.c x n / (4 * (cc n).at' x)) 𝒰 (𝓝 D) := (tendsto_sub hG).1 (t1.congr fun n => by rw [h2, imgNode_e₀]; rfl)
      refine ⟨_, t2, ?_, hc0.mono fun n hn h => absurd h hn⟩
      filter_upwards [hc, hc0, t2.eventually_ne hD0] with n a1 a2 a3
      refine ⟨‖Φ.c x n‖ / 4, by positivity, ?_⟩
      have a4 : Φ.c x n ≠ 0 := fun h => a3 (by rw [h, zero_div])
      have a5 : d n / (Φ.c x n / (4 * (cc n).at' x)) = 4 * (cc n).at' x * (d n / Φ.c x n) := by field_simp
      have a6 : (‖Φ.c x n‖ : ℂ) * (d n / Φ.c x n) = 1 := by rw [← mul_div_assoc, ← a1, div_self a4]
      rw [a5]; push_cast
      linear_combination (-(cc n).at' x) * a6
  have hq0 : ∀ᶠ n in 𝒰, q n ≠ 0 := hq.eventually_ne hD0
  refine ⟨fun n => unit (d n / q n), unit (d₀ / D), norm_unit (div_ne_zero (hne hd₀) hD0), hq0.mono fun n hn => norm_unit (div_ne_zero (hne (hd1 n)) hn),
    tendsto_unit (div_ne_zero (hne hd₀) hD0) (hd.div hq hD0), ?_, fun w => ?_, ?_⟩
  · filter_upwards [hq0, hq1] with n a ⟨t, ht, b⟩ using eq_norm_mul_unit ht (div_ne_zero (hne (hd1 n)) a) b
  · refine (hA₀ w).trans (dir_change hD0 (hne hd₀) ?_)
    have c1 := areaMD_change (𝒟 := 𝒟) (𝒟₁ := 𝒟₁) ξ w.1
    have c2 := areaMD_change (𝒟 := 𝒟) (𝒟₁ := 𝒟₁) (partner ξ) w.2
    rw [hp] at c2
    refine (congrArg₂ (· * ·) c1 c2).trans ?_
    simp only [dProd, hD]; ring
  · filter_upwards [hq0, hq2, hA, R.at_zero x] with n a b c e h0 v
    exact (c (e.1.2 h0) _).trans (dir_change a (hne (hd1 n)) (b h0 v))

end GluedRep

end SFT
