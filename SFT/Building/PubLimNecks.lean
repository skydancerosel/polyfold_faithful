import SFT.Building.PubLimMaps
import SFT.Building.NeckCylinder
import SFT.Building.NeckLimits
import SFT.Building.NeckOscillation
import SFT.Building.NeckAction

/-!
# The necks as holomorphic cylinders

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 7.3 and 10.2.  `B_n → B` in the sense of `PubLim`, with the coordinates of `PubLim.Deg`.

* `PubLim.Setup.punct_nbhd`, `PubLim.Setup.nodal_nbhd`: the only puncture, and the only nodal point, in the neighbourhood of a neck is the nodal point itself, when it is not glued.
* `PubLim.Setup.side_free`, `PubLim.Setup.neck_free`, `PubLim.Setup.point_free`: the images of the coordinates without the centre contain neither punctures nor nodal points.
* **`PubLim.Setup.cylLim`**: the maps of `B_n` in these coordinates converge locally to the map of `B`.
* **`PubLim.Setup.a_node`**: `a_n - s_n → a` on a neck at a node inside a floor.
* **`PubLim.Setup.a_near`**: CHC2 at all points which are not punctures.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General NodalSurface SmallDiskStructure SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {m : ℕ} {H : StableHamiltonian E Q m} {J : H.CompatibleJ}
  {X : NodalSurface 0} {Z : ℕ → NodalSurface 0} {B : BuildingData H (NodedSurface.ofNodal X)} {Bn : ∀ n, BuildingData H (NodedSurface.ofNodal (Z n))}

/-! ## 1. The punctures near a neck, for one map -/

section One

variable {Z : NodalSurface 0} {B' : BuildingData H (NodedSurface.ofNodal Z)} {χ : X.S → OpenPartialHomeomorph X.S ℂ} {r : X.S → X.S → Circle} {φ : X.S → Z.S}
  {gl : X.S → X.S → Prop} {Γ : X.S → X.S → Circle → Z.S} {pt : X.S → Z.S} {𝒟 : SmallDiskStructure X} {F : Set X.S} {l : SphereScale}

namespace PubMap

variable (h : PubMap (Z := NodedSurface.ofNodal Z) B B' χ r φ gl Γ pt) (w : WideDisks χ 𝒟 F l)
include h w

theorem pt_nbhd {x y : General.nodalPts X} {κ : ℝ} (hκ : κ ≤ 16) (hy : ¬ gl y.1 (partner y).1) (ht : pt y.1 ∈ nbhd φ gl Γ pt 𝒟 x κ) : y = x := by
  have h1 : ∀ x' : General.nodalPts X, pt y.1 ∉ side φ 𝒟 x' κ := by
    rintro x' ⟨z, hz, h2⟩
    exact h.ne_pt hy (w.notMem_nodal hz.1 (hz.2.le.trans hκ)) h2
  rcases ht with ht | ht | ht
  · exact absurd ht (h1 x)
  · by_contra hne
    exact disjoint_left.1 (h.disjoint_limC hne fun h3 => by
      rw [h3, partner_partner] at hy; exact fun h4 => hy (h.gl_symm _ _ h4)) ht (pt_mem_limC hy)
  · exact absurd ht.2 (h1 _)

theorem image_nbhd {x : General.nodalPts X} {κ : ℝ} (hκ : κ ≤ 16) {q : X.S} (hq : q ∈ F) (hqn : q ∉ General.nodalPts X) : φ q ∉ nbhd φ gl Γ pt 𝒟 x κ := by
  have h1 : ∀ x' : General.nodalPts X, φ q ∉ side φ 𝒟 x' κ := by
    rintro x' ⟨z, hz, h2⟩
    exact w.notMem x' z (hz.2.le.trans hκ) (h.injOn (w.notMem_nodal hz.1 (hz.2.le.trans hκ)) hqn h2 ▸ hq)
  rintro (ht | ht | ht)
  · exact h1 _ ht
  · exact h.notMem_limC hqn x ht
  · exact h1 _ ht.2

end PubMap

end One

namespace PubLim

variable {P : PubLim (Zn := fun n => NodedSurface.ofNodal (Z n)) B Bn} {𝒟 : SmallDiskStructure X} {F : Set X.S} {l : SphereScale} {𝒰 : Ultrafilter ℕ}

namespace Setup

variable (S : P.Setup J 𝒟 F l 𝒰)
include S

/-- **The punctures of `B_n`** are images of free punctures, or nodal points which are not glued. -/
theorem punct_cases (n : ℕ) {t : (Z n).S} (ht : t ∈ (Bn n).punct) : (∃ p ∈ F, p ∉ General.nodalPts X ∧ P.φ n p = t) ∨ ∃ y : General.nodalPts X, ¬ P.gl n y.1 (partner y).1 ∧ P.pt n y.1 = t := by
  have hfree : ∀ p ∈ B.neg ∪ B.mark ∪ B.pos, p ∈ F ∧ p ∉ General.nodalPts X := fun p hp => ⟨S.free_sub hp, fun h' => disjoint_left.1 S.pub.free_nodal hp h'⟩
  have hif : ∀ a b, (Bn n).IsIface a b → ∃ y : General.nodalPts X, ¬ P.gl n y.1 (partner y).1 ∧ P.pt n y.1 = a ∧ P.pt n (partner y).1 = b ∧ B.IsIface y.1 (partner y).1 := fun a b hab =>
    (S.map n).iface_of S.w (g := P.g ∘ min B.top) (fun q hq => by rw [S.floor_eq n q hq, comp_apply, min_eq_right (S.pub.floor_le q)]) S.pub.floor_const (S.pub_n n).floor_const
      (fun i j hij => S.g_mono (min_le_min_left _ hij) (min_le_left _ _)) S.pub.floor_node hab
  rcases ht with (h | ⟨z, h⟩) | (h | ⟨z, h⟩)
  · rw [(S.map n).pos_eq] at h; obtain ⟨p, hp, rfl⟩ := h
    exact Or.inl ⟨p, (hfree p (Or.inr hp)).1, (hfree p (Or.inr hp)).2, rfl⟩
  · obtain ⟨y, h1, h2, -⟩ := hif _ _ h; exact Or.inr ⟨y, h1, h2⟩
  · rw [(S.map n).neg_eq] at h; obtain ⟨p, hp, rfl⟩ := h
    exact Or.inl ⟨p, (hfree p (Or.inl (Or.inl hp))).1, (hfree p (Or.inl (Or.inl hp))).2, rfl⟩
  · obtain ⟨y, h1, -, h2, -⟩ := hif _ _ h
    exact Or.inr ⟨partner y, by rw [partner_partner]; exact fun h' => h1 ((S.map n).gl_symm _ _ h'), h2⟩

theorem nodal_cases (n : ℕ) {t : (Z n).S} (ht : t ∈ General.nodalPts (Z n)) : ∃ y : General.nodalPts X, ¬ P.gl n y.1 (partner y).1 ∧ P.pt n y.1 = t := by
  obtain ⟨p, hp, htp⟩ := ht
  obtain ⟨a, b, hab, hgl, rfl⟩ := ((S.map n).nodes_iff p).1 hp
  rcases Sym2.mem_iff.1 htp with rfl | rfl
  · obtain ⟨y, rfl, rfl⟩ := PubLim.exists_nodalPair hab; exact ⟨y, hgl, rfl⟩
  · obtain ⟨y, rfl, rfl⟩ := PubLim.exists_nodalPair hab
    exact ⟨partner y, by rw [partner_partner]; exact fun h' => hgl ((S.map n).gl_symm _ _ h'), rfl⟩

theorem punct_nbhd (n : ℕ) {x : General.nodalPts X} {κ : ℝ} (hκ : κ ≤ 16) {t : (Z n).S} (ht : t ∈ P.nb 𝒟 n x κ) (h : t ∈ (Bn n).punct ∨ t ∈ General.nodalPts (Z n)) : ¬ P.gl n x.1 (partner x).1 ∧ P.pt n x.1 = t := by
  have key : (∃ y : General.nodalPts X, ¬ P.gl n y.1 (partner y).1 ∧ P.pt n y.1 = t) → ¬ P.gl n x.1 (partner x).1 ∧ P.pt n x.1 = t := by
    rintro ⟨y, h1, rfl⟩
    obtain rfl := (S.map n).pt_nbhd S.w hκ h1 ht
    exact ⟨h1, rfl⟩
  rcases h with h | h
  · rcases S.punct_cases n h with ⟨p, h1, h2, rfl⟩ | h
    · exact absurd ht ((S.map n).image_nbhd S.w hκ h1 h2)
    · exact key h
  · exact key (S.nodal_cases n h)

/-- The images of points of `X` which are not special. -/
theorem image_free (n : ℕ) {q : X.S} (hq : q ∉ General.nodalPts X) (hF : q ∉ F) : P.φ n q ∉ (Bn n).punct ∧ P.φ n q ∉ General.nodalPts (Z n) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases S.punct_cases n h with ⟨p, h1, h2, h3⟩ | ⟨y, h1, h2⟩
    · exact hF ((S.map n).injOn h2 hq h3 ▸ h1)
    · exact (S.map n).ne_pt h1 hq h2.symm
  · obtain ⟨y, h1, h2⟩ := S.nodal_cases n h
    exact (S.map n).ne_pt h1 hq h2.symm

/-! ## 2. The images of the coordinates -/

/-- **The coordinate on a neck has values in the neighbourhood of the neck.** -/
theorem side_sub {x : General.nodalPts X} {c : ℕ → ℂ} {a b : ∀ n, OpenPartialHomeomorph (Z n).S ℂ} (C : P.NeckCoords 𝒟 𝒰 x c a b) : ∀ᶠ n in 𝒰, ∀ z ∈ neckTarget (c n), (a n).symm z ∈ P.nb 𝒟 n x 2 := by
  have h4 : (0 : ℝ) < 1 / 4 := by norm_num
  filter_upwards [C.side.inv (1 / 4) (1 / 8) h4 (by norm_num), C.side'.inv (1 / 4) (1 / 8) h4 (by norm_num), C.side.sup _ h4 le_rfl, C.side.target, C.symm,
    (C.glued.imp (fun h => h) And.left : (∀ᶠ n in 𝒰, P.gl n x.1 (partner x).1 ∧ c n ≠ 0) ∨ _).elim (fun h => h.mono fun n hn (_ : c n ≠ 0) => hn.1) fun h => by
      have h2 : ∀ n, c n = 0 := by
        rcases C.glued with h3 | h3
        · obtain ⟨n, a1, a2⟩ := (h3.and h).exists; exact absurd a1.1 a2.1
        · exact h3.2
      exact Eventually.of_forall fun n hn => absurd (h2 n) hn] with n h1 h1' h2 h3 h5 h6 z hz
  have key : 1 / 4 ≤ ‖z‖ → (a n).symm z ∈ P.nb 𝒟 n x 2 := fun h7 => by
    obtain ⟨z', h8, h9⟩ := h1 z h7 (hz.1.trans one_lt_two)
    have h10 := abs_norm_sub_norm_le z' z
    rw [abs_le] at h10
    exact Or.inl ⟨z', ⟨by linarith [h10.1], by linarith [h10.2, hz.1]⟩, h9.symm⟩
  by_cases h7 : 1 / 4 ≤ ‖z‖
  · exact key h7
  have h8 : (a n).symm z ∈ (a n).source := (a n).map_target (by rw [h3]; exact hz)
  have h9 : a n ((a n).symm z) = z := (a n).right_inv (by rw [h3]; exact hz)
  by_cases h10 : c n = 0 ∨ ‖c n‖ < 1 / 4 * ‖z‖
  · refine PubMap.nbhd_mono (by norm_num) (h2 _ h8 ?_ ?_) <;> rw [h9]
    · exact not_le.1 h7
    · exact h10
  · rw [not_or, not_lt] at h10
    have h11 := hz.2.resolve_left h10.1
    have h12 : 0 < ‖z‖ := (norm_nonneg _).trans_lt h11
    obtain ⟨z', h13, h14⟩ := h1' (c n / z) (by rw [norm_div, le_div_iff₀ h12]; exact h10.2) (by rw [norm_div, div_lt_iff₀ h12]; linarith)
    have h15 : ‖c n / z‖ < 1 := by rw [norm_div, div_lt_one h12]; exact h11
    have h16 : 1 / 4 ≤ ‖c n / z‖ := by rw [norm_div, le_div_iff₀ h12]; exact h10.2
    have h17 := abs_norm_sub_norm_le z' (c n / z)
    rw [abs_le] at h17
    refine Or.inr (Or.inr ⟨h6 h10.1, z', ⟨by linarith [h17.1], by linarith [h17.2]⟩, ?_⟩)
    rw [h5 h10.1 z h11 hz.1]; exact h14.symm

theorem neck_free {x : General.nodalPts X} {c : ℕ → ℂ} {a b : ∀ n, OpenPartialHomeomorph (Z n).S ℂ} (C : P.NeckCoords 𝒟 𝒰 x c a b) :
    ∀ᶠ n in 𝒰, ∀ z ∈ neckTarget (c n), z ≠ 0 → (a n).symm z ∉ (Bn n).punct ∧ (a n).symm z ∉ General.nodalPts (Z n) := by
  have h0 : ∀ᶠ n in 𝒰, ¬ P.gl n x.1 (partner x).1 → c n = 0 ∧ (a n).symm 0 = P.pt n x.1 := by
    rcases C.glued with h | ⟨h, h'⟩
    · exact h.mono fun n hn h' => absurd hn.1 h'
    · exact h.mono fun n hn _ => ⟨h' n, hn.2.1⟩
  filter_upwards [S.side_sub C, h0, C.side.target] with n h1 h2 h3 z hz hz0
  have key : ¬ ((a n).symm z ∈ (Bn n).punct ∨ (a n).symm z ∈ General.nodalPts (Z n)) := fun h => by
    obtain ⟨h4, h5⟩ := S.punct_nbhd n (by norm_num) (h1 z hz) h
    obtain ⟨h6, h7⟩ := h2 h4
    rw [← h7] at h5
    refine hz0 ((a n).symm.injOn (show z ∈ (a n).target by rw [h3]; exact hz) (show (0 : ℂ) ∈ (a n).target by rw [h3, h6]; exact ⟨by simp, Or.inl rfl⟩) h5.symm)
  exact not_or.1 key

theorem point_free (D : P.Deg 𝒟 F 𝒰) {q : X.S} (hq : q ∉ General.nodalPts X) :
    ∀ᶠ n in 𝒰, ∀ z ∈ neckTarget 0, z ≠ 0 → (D.inp.coords q n).symm z ∉ (Bn n).punct ∧ (D.inp.coords q n).symm z ∉ General.nodalPts (Z n) := by
  have h4 : (0 : ℝ) < 1 / 4 := by norm_num
  have h0 := (D.coord q hq).2.2.2.2
  filter_upwards [(D.coords q hq).inv (1 / 4) (1 / 8) h4 (by norm_num), (D.coords q hq).sup _ h4 le_rfl, (D.coords q hq).target, D.centre q hq] with n h1 h2 h3 h5 z hz hz0
  have key : ∃ z', z' ≠ 0 ∧ ‖z'‖ ≤ 16 ∧ (D.inp.coords q n).symm z = P.φ n ((D.inp.coord q).symm z') := by
    have hzt : z ∈ (D.inp.coords q n).target := by rw [h3]; exact hz
    by_cases h7 : 1 / 4 ≤ ‖z‖
    · obtain ⟨z', h8, h9⟩ := h1 z h7 (hz.1.trans one_lt_two)
      have h10 := abs_norm_sub_norm_le z' z
      rw [abs_le] at h10
      exact ⟨z', norm_pos_iff.1 (by linarith [h10.1]), by linarith [h10.2, hz.1], h9⟩
    · have h9 := (D.inp.coords q n).right_inv hzt
      rcases h2 _ ((D.inp.coords q n).map_target hzt) (by rw [h9]; exact not_le.1 h7) (Or.inl rfl) with ⟨z', h10, h11⟩ | ⟨_, h11⟩
      · exact ⟨z', norm_pos_iff.1 h10.1, by linarith [h10.2], h11.symm⟩
      · refine absurd ?_ hz0
        rw [← h9, ← h11]; exact h5.2
  obtain ⟨z', h7, h8, h9⟩ := key
  rw [h9]
  exact S.image_free n (h0 z' h8).1 ((h0 z' h8).2 h7)

/-! ## 3. The local convergence in the coordinates -/

omit S in
theorem expPolar_mem {c : ℂ} {p : ℝ × ℝ} (h0 : 0 < p.1) (h : c = 0 ∨ ‖c‖ < Real.exp (-2 * Real.pi * p.1)) : expPolar p ∈ neckTarget c := by
  refine ⟨?_, ?_⟩
  · rw [GWMemoir.norm_expPolar, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  · rw [GWMemoir.norm_expPolar]; exact h

omit S in
theorem eventually_expPolar_mem {c : ℕ → ℂ} (hc : Tendsto c 𝒰 (𝓝 0)) (s : ℝ) : ∀ᶠ n in 𝒰, ∀ p : ℝ × ℝ, 0 < p.1 → p.1 ≤ s → expPolar p ∈ neckTarget (c n) := by
  filter_upwards [hc.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < Real.exp (-2 * Real.pi * s) by rw [norm_zero]; exact Real.exp_pos _))] with n hn p h0 h1
  exact expPolar_mem h0 (Or.inr (hn.trans_le (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos]))))

variable [T2Space Q] [CompactSpace Q]

/-- **The maps of `B_n` in the coordinates converge locally** to the map of `B` in polar coordinates. -/
theorem cylLim (D : P.Deg 𝒟 F 𝒰) {ψ : OpenPartialHomeomorph X.S ℂ} (hψ : P1soHolChart X ψ) (hψt : closedBall 0 16 ⊆ ψ.target) (hψn : ∀ z, 0 < ‖z‖ → ‖z‖ ≤ 16 → ψ.symm z ∉ General.nodalPts X ∧ ψ.symm z ∉ B.punct) {x : X.S} (hx : ψ.symm 0 = x)
    {c : ℕ → ℂ} {W : ∀ n, OpenPartialHomeomorph (Z n).S ℂ} {A : ∀ n, ℝ → Set (Z n).S} (C : SideChart 𝒰 (fun n z => P.φ n (ψ.symm z)) c W A) (hc : Tendsto c 𝒰 (𝓝 0))
    (hp : ∀ᶠ n in 𝒰, ∀ z ∈ neckTarget (c n), z ≠ 0 → (W n).symm z ∉ (Bn n).punct ∧ (W n).symm z ∉ General.nodalPts (Z n)) :
    CylLim 𝒰 J (fun n p => (Bn n).a ((W n).symm (expPolar p))) (fun n p => (Bn n).u ((W n).symm (expPolar p))) (P.s (B.floor x)) (fun p => B.a (ψ.symm (expPolar p))) (fun p => B.u (ψ.symm (expPolar p))) := by
  have hn1 : ∀ p : ℝ × ℝ, 0 < p.1 → ‖expPolar p‖ < 1 := fun p h => by rw [GWMemoir.norm_expPolar, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  have hn0 : ∀ p : ℝ × ℝ, 0 < ‖expPolar p‖ := fun p => norm_pos_iff.2 (expPolar_ne_zero p)
  have hfl : ∀ z : ℂ, ‖z‖ ≤ 16 → B.floor (ψ.symm z) = B.floor x := fun z hz => by
    have h1 : IsPreconnected (ψ.symm '' closedBall 0 16) := (convex_closedBall (0 : ℂ) 16).isPreconnected.image _ (ψ.continuousOn_symm.mono hψt)
    rw [← hx]
    exact S.pub.floor_const.apply_eq_of_isPreconnected h1 (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hz)) (mem_image_of_mem _ (by simp))
  have key : ∀ p : ℝ × ℝ, 0 < p.1 → ∀ ζ : ℕ → ℝ × ℝ, Tendsto ζ 𝒰 (𝓝 p) → ∃ q' : ℕ → X.S, Tendsto q' 𝒰 (𝓝 (ψ.symm (expPolar p))) ∧ ∀ᶠ n in 𝒰, (W n).symm (expPolar (ζ n)) = P.φ n (q' n) := fun p h0 ζ hζ => by
    have h1 : Tendsto (fun n => expPolar (ζ n)) 𝒰 (𝓝 (expPolar p)) := (GWMemoir.contDiff_expPolar.continuous.tendsto p).comp hζ
    obtain ⟨ζ', h2, h3⟩ := C.lift S.le (expPolar_ne_zero p) ((hn1 p h0).trans one_lt_two) h1
    exact ⟨fun n => ψ.symm (ζ' n), (ψ.continuousAt_symm (hψt (mem_closedBall_zero_iff.2 (by linarith [hn1 p h0])))).tendsto.comp h2, h3⟩
  refine ⟨fun p h0 ζ hζ => ?_, fun p h0 ζ hζ => ?_, ?_, fun s => ?_⟩
  · obtain ⟨q', h2, h3⟩ := key p h0 ζ hζ
    obtain ⟨h4, h5⟩ := hψn _ (hn0 p) (by linarith [hn1 p h0])
    have h6 := (P.a_lim _ h4 h5).comp ((tendsto_id'.2 S.le : Tendsto (fun n : ℕ => n) 𝒰 atTop).prodMk h2)
    refine h6.congr' (h3.mono fun n hn => ?_)
    show (Bn n).a (P.φ n (q' n)) - _ = (Bn n).a _ - _
    rw [hn, hfl _ (by linarith [hn1 p h0])]; rfl
  · obtain ⟨q', h2, h3⟩ := key p h0 ζ hζ
    obtain ⟨h4, h5⟩ := hψn _ (hn0 p) (by linarith [hn1 p h0])
    exact S.u_near D h5 (D.near_iff.2 (Or.inl ⟨h4, q', h2, h3⟩))
  · exact S.pub.isJCyl_neck hψ fun p h0 => ⟨hψt (mem_closedBall_zero_iff.2 (by linarith [hn1 p h0])), (hψn _ (hn0 p) (by linarith [hn1 p h0])).2⟩
  · filter_upwards [hp, C.hol, C.target, eventually_expPolar_mem hc s] with n a1 a2 a3 a4
    exact (S.pub_n n).isJCyl_neck a2 fun p h0 => ⟨by rw [a3]; exact a4 p h0.1 h0.2.le, (a1 _ (a4 p h0.1 h0.2.le) (expPolar_ne_zero p)).1⟩

/-- The local convergence on a neck. -/
theorem cylLim_neck (D : P.Deg 𝒟 F 𝒰) (x : General.nodalPts X) :
    CylLim 𝒰 J (fun n p => (Bn n).a ((D.inp.W x n).symm (expPolar p))) (fun n p => (Bn n).u ((D.inp.W x n).symm (expPolar p))) (P.s (B.floor x.1)) (fun p => B.a (𝒟.pt x (expPolar p))) (fun p => B.u (𝒟.pt x (expPolar p))) :=
  S.cylLim D (ψ := 𝒟.chart x) ⟨(𝒟.hol x).smooth, (𝒟.hol x).smooth_symm, (𝒟.hol x).holo⟩ (S.w.target x) (fun _ h0 h1 => ⟨S.w.notMem_nodal h0 h1, S.notMem_punct h0 h1⟩) (WideDisks.pt_zero x) (D.neck x).side (D.neck x).lim (S.neck_free (D.neck x))

/-- The local convergence near a point which is not nodal. -/
theorem cylLim_point (D : P.Deg 𝒟 F 𝒰) {q : X.S} (hq : q ∉ General.nodalPts X) :
    CylLim 𝒰 J (fun n p => (Bn n).a ((D.inp.coords q n).symm (expPolar p))) (fun n p => (Bn n).u ((D.inp.coords q n).symm (expPolar p))) (P.s (B.floor q)) (fun p => B.a ((D.inp.coord q).symm (expPolar p)))
      (fun p => B.u ((D.inp.coord q).symm (expPolar p))) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := D.coord q hq
  refine S.cylLim D h1 h4 (fun z h0 hz => ⟨(h5 z hz).1, fun h => ?_⟩) (by rw [← h3]; exact (D.inp.coord q).left_inv h2) (D.coords q hq) tendsto_const_nhds (S.point_free D hq)
  rcases B.punct_subset_special h with h | h
  · exact (h5 z hz).2 (norm_pos_iff.1 h0) (S.free_sub h)
  · exact (h5 z hz).1 h

/-! ## 4. The nodes inside a floor -/

/-- **The oscillation of `a_n` on the neck of a node inside a floor is small**, away from the two ends, uniformly in the length. -/
theorem exists_osc (D : P.Deg 𝒟 F 𝒰) {x : General.nodalPts X} (hx : x.1 ∉ B.punct) {η : ℝ} (hη : 0 < η) (σ : ℝ) :
    ∃ s₁, σ ≤ s₁ ∧ 0 < s₁ ∧ ∀ᶠ n in 𝒰, ∀ p p' : ℝ × ℝ, s₁ ≤ p.1 → s₁ ≤ p'.1 → (D.inp.c x n = 0 ∨ ‖D.inp.c x n‖ ≤ Real.exp (-2 * Real.pi * s₁) * Real.exp (-2 * Real.pi * p.1)) →
      (D.inp.c x n = 0 ∨ ‖D.inp.c x n‖ ≤ Real.exp (-2 * Real.pi * s₁) * Real.exp (-2 * Real.pi * p'.1)) → |(Bn n).a ((D.inp.W x n).symm (expPolar p)) - (Bn n).a ((D.inp.W x n).symm (expPolar p'))| ≤ η := by
  have hpi := Real.pi_pos
  set q₀ := B.u x.1 with hq₀
  have hqs : q₀ ∈ (chartAt E q₀).source := mem_chart_source E q₀
  have h0 : (cylChart J.Jtilde q₀ (extChartAt 𝓘(ℝ, E) q₀ q₀) (1, 0)).2 ≠ 0 := by
    have e : (cylChart J.Jtilde q₀ (extChartAt 𝓘(ℝ, E) q₀ q₀) (1, 0)).2 = coframeAt (E := E) q₀ q₀ (H.reeb q₀) := by
      rw [cylChart, (extChartAt 𝓘(ℝ, E) q₀).left_inv (mem_extChartAt_source q₀)]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, idProd_apply, idProd_apply]
      rw [map_zero, J.Jtilde_apply]
      show coframeAt (E := E) q₀ q₀ ((1 : ℝ) • H.reeb q₀ + J.J q₀ 0) = _
      rw [map_zero, one_smul, add_zero]
    rw [e]
    intro h1
    refine reeb_ne_zero H q₀ ?_
    have h2 := congrArg (frameAt (E := E) q₀ q₀) h1
    rwa [frameAt_coframeAt hqs, map_zero] at h2
  obtain ⟨r, hr, hosc⟩ := exists_neck_osc (K := fun e => cylChart J.Jtilde q₀ e) (isOpen_extChartAt_target q₀) (mem_extChartAt_target q₀) (J.toCylJ.smooth q₀) (fun e he v => cylChart_sq J.toCylJ.sq he v) h0 hη
  set U : Set Q := (extChartAt 𝓘(ℝ, E) q₀).source ∩ extChartAt 𝓘(ℝ, E) q₀ ⁻¹' ball (extChartAt 𝓘(ℝ, E) q₀ q₀) r with hU
  have hUo : IsOpen U := (continuousOn_extChartAt q₀).isOpen_inter_preimage (isOpen_extChartAt_source q₀) isOpen_ball
  obtain ⟨κ₀, hκ₀, hκ₀1, hmem⟩ := S.exists_node_mem hx hUo ⟨mem_extChartAt_source q₀, mem_ball_self hr⟩
  -- the beginning of the strip
  obtain ⟨s₀, hs₀, hs₀σ, hκ1, hκ2⟩ : ∃ s₀ : ℝ, 0 < s₀ ∧ σ ≤ s₀ ∧ Real.exp (-2 * Real.pi * s₀) ≤ 1 / 4 ∧ 2 * Real.exp (-2 * Real.pi * s₀) ≤ κ₀ := by
    have h1 : Tendsto (fun s : ℝ => Real.exp (-2 * Real.pi * s)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by nlinarith))
    obtain ⟨s₀, h2, h3, h4⟩ := ((h1.eventually (gt_mem_nhds (lt_min (show (0 : ℝ) < 1 / 4 by norm_num) (half_pos hκ₀)))).and ((eventually_gt_atTop 0).and (eventually_ge_atTop σ))).exists
    exact ⟨s₀, h3, h4, h2.le.trans (min_le_left _ _), by linarith [h2.trans_le (min_le_right _ _)]⟩
  refine ⟨s₀ + 1, by linarith, by linarith, ?_⟩
  have C := D.neck x
  filter_upwards [hmem, C.side.sup _ (Real.exp_pos (-2 * Real.pi * s₀)) hκ1, C.side.target, C.side.hol, S.neck_free C] with n b1 b2 b3 b4 b5 p p' hp hp' hcp hcp'
  set c := D.inp.c x n with hcdef
  set M := max p.1 p'.1 with hM
  have hcM : c = 0 ∨ ‖c‖ ≤ Real.exp (-2 * Real.pi * (s₀ + 1)) * Real.exp (-2 * Real.pi * M) := by
    rcases max_choice p.1 p'.1 with h | h <;> rw [hM, h]
    · exact hcp
    · exact hcp'
  have key : ∀ v : ℝ × ℝ, v.1 ∈ Ioo s₀ (M + 1) → expPolar v ∈ neckTarget c ∧ (Bn n).u ((D.inp.W x n).symm (expPolar v)) ∈ U := fun v hv => by
    have h1 : c = 0 ∨ ‖c‖ < Real.exp (-2 * Real.pi * s₀) * Real.exp (-2 * Real.pi * v.1) := hcM.imp_right fun h => h.trans_lt (by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_lt_exp]; nlinarith [hv.2])
    have h2 : expPolar v ∈ neckTarget c := expPolar_mem (hs₀.trans hv.1) (h1.imp_right fun h => h.trans_le (mul_le_of_le_one_left (Real.exp_pos _).le (by linarith)))
    have h3 : expPolar v ∈ (D.inp.W x n).target := by rw [b3]; exact h2
    refine ⟨h2, b1 _ (PubMap.nbhd_mono hκ2 (b2 _ ((D.inp.W x n).map_target h3) ?_ ?_)) (b5 _ h2 (expPolar_ne_zero v)).1⟩ <;> rw [(D.inp.W x n).right_inv h3, GWMemoir.norm_expPolar]
    · rw [Real.exp_lt_exp]; nlinarith [hv.1]
    · exact h1
  have hJ : IsJCyl J (Ioo s₀ (M + 1)) (fun p => (Bn n).a ((D.inp.W x n).symm (expPolar p))) (fun p => (Bn n).u ((D.inp.W x n).symm (expPolar p))) :=
    (S.pub_n n).isJCyl_neck b4 fun v hv => ⟨by rw [b3]; exact (key v hv).1, (b5 _ (key v hv).1 (expPolar_ne_zero v)).1⟩
  have h2 := hosc _ s₀ (M + 1) (hJ.chartCurve_of isOpen_Ioo (q₀ := q₀) (O := {z : ℂ | s₀ < z.re ∧ z.re < M + 1}) (fun z hz => hz) fun z hz => by rw [← extChartAt_source 𝓘(ℝ, E)]; exact (key (z.re, z.im) hz).2.1)
    (fun z => by simp only [Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, add_zero, expPolar_add_one]) (fun z h1 h2 => (mem_ball_iff_norm.1 (key (z.re, z.im) ⟨h1, h2⟩).2.2).le)
    ⟨p.1, p.2⟩ ⟨p'.1, p'.2⟩ hp (by change p.1 + 1 ≤ _; linarith [le_max_left p.1 p'.1]) hp' (by change p'.1 + 1 ≤ _; linarith [le_max_right p.1 p'.1])
  exact (norm_fst_le _).trans h2

/-- **CHC2 at a node inside a floor**, on the whole neck. -/
theorem a_node (D : P.Deg 𝒟 F 𝒰) {x : General.nodalPts X} (hx : x.1 ∉ B.punct) {t : ∀ n, (Z n).S} (ht : ∀ κ, 0 < κ → ∀ᶠ n in 𝒰, t n ∈ P.nb 𝒟 n x κ) :
    Tendsto (fun n => (Bn n).a (t n) - P.s (B.floor x.1) n) 𝒰 (𝓝 (B.a x.1)) := by
  have hpi := Real.pi_pos
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hη : 0 < ε / 4 := by linarith
  -- `a` near `x`
  have h1 : ContinuousAt (fun z => B.a (𝒟.pt x z)) 0 := by
    have h2 : ContinuousAt (𝒟.pt x) 0 := (𝒟.chart x).continuousAt_symm (S.w.target x (by simp))
    exact ContinuousAt.comp (g := B.a) (by rw [WideDisks.pt_zero]; exact (S.pub.smooth_a _ hx).continuousAt) h2
  obtain ⟨κ₁, hκ₁, h2⟩ := Metric.continuousAt_iff.1 h1 (ε / 4) hη
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, ∀ s, σ ≤ s → Real.exp (-2 * Real.pi * s) < κ₁ := by
    have h1 : Tendsto (fun s : ℝ => Real.exp (-2 * Real.pi * s)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by nlinarith))
    exact eventually_atTop.1 (h1.eventually (gt_mem_nhds hκ₁))
  obtain ⟨s₁, hs₁σ, hs₁, hosc⟩ := S.exists_osc D hx hη σ
  have C := D.neck x
  have h3 := (S.cylLim_neck D x).lim_a (s₁, 0) hs₁ (fun _ => (s₁, 0)) tendsto_const_nhds
  have h4 : dist (B.a (𝒟.pt x (expPolar (s₁, 0)))) (B.a x.1) < ε / 4 := by
    have := h2 (x := expPolar (s₁, 0)) (by rw [dist_zero_right, GWMemoir.norm_expPolar]; exact hσ _ hs₁σ)
    rwa [WideDisks.pt_zero] at this
  have hE := Real.exp_pos (-2 * Real.pi * s₁)
  have hE1 : Real.exp (-2 * Real.pi * s₁) < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
  have hκ : 0 < Real.exp (-2 * Real.pi * s₁) / 4 := by positivity
  have htp : ∀ᶠ n in 𝒰, t n ∉ (Bn n).punct := by
    rcases 𝒰.em fun n => t n ∈ (Bn n).punct with h | h
    · exact absurd (S.mem_punct_of_near D (D.near_iff.2 (Or.inr ⟨x.2, ht⟩)) h) hx
    · exact h
  filter_upwards [hosc, Metric.tendsto_nhds.1 h3 _ hη, ht _ hκ, C.side.sub _ hκ (by linarith), C.side.target, htp,
    C.lim.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < Real.exp (-2 * Real.pi * s₁) * Real.exp (-2 * Real.pi * s₁) by rw [norm_zero]; positivity))] with n b1 b2 b3 b4 b5 b6 b7
  obtain ⟨d1, d2, d3⟩ := b4 _ b3
  have key : |(Bn n).a (t n) - (Bn n).a ((D.inp.W x n).symm (expPolar (s₁, 0)))| ≤ ε / 4 := by
    by_cases hz : D.inp.W x n (t n) = 0
    · -- the nodal point
      have hc : D.inp.c x n = 0 := d3.resolve_right fun h => by rw [hz, norm_zero, mul_zero] at h; exact absurd h (norm_nonneg _).not_gt
      have h5 : (D.inp.W x n).symm 0 = t n := by rw [← hz]; exact (D.inp.W x n).left_inv d1
      have h6 : ContinuousAt (fun z => (Bn n).a ((D.inp.W x n).symm z)) 0 := by
        have h7 : ContinuousAt (D.inp.W x n).symm 0 := (D.inp.W x n).continuousAt_symm (hz ▸ (D.inp.W x n).map_source d1)
        exact ContinuousAt.comp (g := (Bn n).a) (by rw [h5]; exact ((S.pub_n n).smooth_a _ b6).continuousAt) h7
      have h8 : Tendsto (fun s : ℝ => expPolar (s, 0)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simp only [GWMemoir.norm_expPolar]
        exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by nlinarith))
      have h9 := h6.tendsto.comp h8
      rw [h5] at h9
      exact le_of_tendsto (h9.sub_const ((Bn n).a ((D.inp.W x n).symm (expPolar (s₁, 0))))).abs ((eventually_ge_atTop s₁).mono fun s hs => b1 (s, 0) (s₁, 0) hs le_rfl (Or.inl hc) (Or.inl hc))
    · obtain ⟨p, hp, -⟩ := GWMemoir.exists_expPolar_eq hz
      have h5 : (D.inp.W x n).symm (expPolar p) = t n := by rw [hp]; exact (D.inp.W x n).left_inv d1
      rw [← hp, GWMemoir.norm_expPolar] at d2 d3
      rw [← h5]
      refine b1 p (s₁, 0) ?_ le_rfl (d3.imp_right fun h => h.le.trans ?_) (Or.inr b7.le)
      · have : Real.exp (-2 * Real.pi * p.1) < Real.exp (-2 * Real.pi * s₁) := by linarith
        rw [Real.exp_lt_exp] at this; nlinarith
      · exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  rw [Real.dist_eq] at *
  rw [abs_lt] at *; rw [abs_le] at key
  constructor <;> linarith [key.1, key.2, b2.1, b2.2, h4.1, h4.2]

/-- **CHC2**: `a_n(t_n) - s_j(n) → a(x)` if `t_n` is near `x`, and `x` is a point of the floor `j` which is not a puncture. -/
theorem a_near (D : P.Deg 𝒟 F 𝒰) {t : ∀ n, (Z n).S} {x : X.S} (hx : x ∉ B.punct) (h : Near D.inp.degeneration t x) : Tendsto (fun n => (Bn n).a (t n) - P.s (B.floor x) n) 𝒰 (𝓝 (B.a x)) := by
  rcases D.near_iff.1 h with ⟨hxn, q', hq', ht⟩ | ⟨hxn, ht⟩
  · have h6 := (P.a_lim _ hxn hx).comp ((tendsto_id'.2 S.le : Tendsto (fun n : ℕ => n) 𝒰 atTop).prodMk hq')
    refine h6.congr' (ht.mono fun n hn => ?_)
    show (Bn n).a (P.φ n (q' n)) - _ = (Bn n).a _ - _
    rw [hn]; rfl
  · exact S.a_node D (x := ⟨x, hxn⟩) hx ht

end Setup

end PubLim

end SFT
