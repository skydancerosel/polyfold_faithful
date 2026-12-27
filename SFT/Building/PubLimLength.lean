import SFT.Building.PubLimPunctures

/-!
# The length of a neck between two floors

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.  `B_n → B` in the sense of `PubLim`, `B` on a connected noded surface.  If the floors `j` and `j + 1` of `B` lie in
the same floor of `B_n`, then the difference of the shifts tends to infinity.  In 7.3 this is not a part of the definition; it follows from the convergence on the neck of an interface pair.

* `BuildingData.IsPubBuilding.exists_iface`: on a connected surface there is an interface pair between two consecutive floors.
* **`PubLim.Setup.neck_decay`**: a glued neck at a puncture is near a trivial cylinder, with a rate from both ends.
* **`PubLim.Setup.s_succ`**: `s_{j+1}(n) - s_j(n) → ∞`.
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

/-- **On a connected noded surface there is an interface pair between two consecutive floors.** -/
theorem BuildingData.IsPubBuilding.exists_iface (hB : B.IsPubBuilding J) {j : ℕ} (hj : j < B.top) : ∃ x : General.nodalPts X, B.IsIface x.1 (partner x).1 ∧ B.floor x.1 = j := by
  by_contra hno
  have hno' : ∀ a b, s(a, b) ∈ X.nodes → (B.floor a ≤ j ↔ B.floor b ≤ j) := by
    have key : ∀ a b, B.IsIface a b → B.floor a ≠ j := fun a b hab h => by
      obtain ⟨x, rfl, rfl⟩ := PubLim.exists_nodalPair hab.1
      exact hno ⟨x, hab, h⟩
    intro a b hab
    rcases hB.floor_node a b hab with h | h | h
    · rw [h]
    · have h1 := key _ _ h; have h2 := h.2; omega
    · have h1 := key _ _ h; have h2 := h.2; omega
  have := X.connected
  let f : (Quot fun x y : X.S => s(x, y) ∈ X.nodes) → Prop := Quot.lift (fun a => B.floor a ≤ j) fun a b hab => propext (hno' a b hab)
  have hf : IsLocallyConstant f := by
    refine IsLocallyConstant.iff_isOpen_fiber.2 fun y => ?_
    have h1 : IsLocallyConstant fun a : X.S => (B.floor a ≤ j : Prop) := hB.floor_const.comp fun k : ℕ => k ≤ j
    exact isOpen_coinduced.2 (h1.isOpen_fiber y)
  obtain ⟨a, ha, -⟩ := hB.nontrivial j hj.le
  obtain ⟨b, hb, -⟩ := hB.nontrivial (j + 1) hj
  have h2 := hf.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ (Quot.mk _ a)) (mem_univ (Quot.mk _ b))
  have h3 : (B.floor a ≤ j) = (B.floor b ≤ j) := h2
  rw [ha, hb] at h3
  exact absurd (h3.mp le_rfl) (by omega)

theorem fderiv_reflect (g : ℝ × ℝ → ℝ) (v q : ℝ × ℝ) : fderiv ℝ (fun p => g (v - p)) q = -fderiv ℝ g (v - q) := by
  have h1 : (fun p => g (v - p)) = (fun p => g (v + p)) ∘ (ContinuousLinearEquiv.neg ℝ : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) := funext fun p => by
    change g (v - p) = g (v + -p); rw [sub_eq_add_neg]
  rw [h1, ContinuousLinearEquiv.comp_right_fderiv, fderiv_comp_add_left]
  refine ContinuousLinearMap.ext fun w => ?_
  change fderiv ℝ g (v + -q) (-w) = -fderiv ℝ g (v - q) w
  rw [map_neg, sub_eq_add_neg]

theorem expPolar_sub_div {c : ℂ} {v : ℝ × ℝ} (hv : expPolar v = c) (p : ℝ × ℝ) : c / expPolar p = expPolar (v - p) := by
  rw [div_eq_iff (expPolar_ne_zero p), ← expPolar_add', sub_add_cancel, hv]

namespace PubLim

variable {P : PubLim (Zn := fun n => NodedSurface.ofNodal (Z n)) B Bn} {𝒟 : SmallDiskStructure X} {F : Set X.S} {l : SphereScale} {𝒰 : Ultrafilter ℕ}

/-- The two coordinates of a glued neck, in polar coordinates. -/
theorem NeckCoords.polar_eq {x : General.nodalPts X} {c : ℕ → ℂ} {a b : ∀ n, OpenPartialHomeomorph (Z n).S ℂ} (C : P.NeckCoords 𝒟 𝒰 x c a b) :
    ∀ᶠ n in 𝒰, ∀ v : ℝ × ℝ, expPolar v = c n → ∀ p : ℝ × ℝ, 0 < p.1 → p.1 < v.1 → (a n).symm (expPolar p) = (b n).symm (expPolar (v - p)) := by
  filter_upwards [C.symm] with n hn v hv p h0 h1
  have hc : c n ≠ 0 := hv ▸ expPolar_ne_zero v
  rw [hn hc (expPolar p), expPolar_sub_div hv]
  · rw [← hv, GWMemoir.norm_expPolar, GWMemoir.norm_expPolar, Real.exp_lt_exp]; nlinarith [Real.pi_pos]
  · rw [GWMemoir.norm_expPolar, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]

theorem tendsto_length {c : ℕ → ℂ} (hc : Tendsto c 𝒰 (𝓝 0)) {v : ℕ → ℝ × ℝ} (hv : ∀ᶠ n in 𝒰, expPolar (v n) = c n) : Tendsto (fun n => (v n).1) 𝒰 atTop := by
  refine tendsto_atTop.2 fun s => ?_
  filter_upwards [hv, hc.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < Real.exp (-2 * Real.pi * s) by rw [norm_zero]; exact Real.exp_pos _))] with n h1 h2
  rw [← h1, GWMemoir.norm_expPolar, Real.exp_lt_exp] at h2
  nlinarith [Real.pi_pos]

namespace Setup

variable (S : P.Setup J 𝒟 F l 𝒰) [T2Space Q] [CompactSpace Q]
include S

/-- **A glued neck at a puncture is near a trivial cylinder**, with a rate from both ends. -/
theorem neck_decay (hm : 2 ≤ m) (δ : WeightSequence J) (D : P.Deg 𝒟 F 𝒰) {A : ℝ} (hA : ∀ n, (NodedSurface.ofNodal (Z n)).surfaceIntegral (pullOm H.om (Bn n).u) ≤ A) {x : General.nodalPts X} {b : Bool} (hb : B.IsSign x.1 (sgn b))
    {R : orbits H} (hR : B.orbit x.1 = some R) {γ : EmbeddedLoop E Q} (hγ : γ ∈ R.1.reps) (hE : EndLimit b R.1 γ.1 (fun p => B.a (𝒟.pt x (expPolar p))) (fun p => B.u (𝒟.pt x (expPolar p))))
    {N : ℕ} {Φ : Q → RN N} (hΦ : IsProperEmbedding E Φ) {v : ℕ → ℝ × ℝ} (hv : ∀ᶠ n in 𝒰, expPolar (v n) = D.inp.c x n) :
    ∃ μ, 0 < μ ∧ ∃ S₁ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in 𝒰, ∃ c k : ℝ, ∀ p : ℝ × ℝ, S₁ < p.1 → p.1 < (v n).1 - S₁ →
      ‖(((Bn n).a ((D.inp.W x n).symm (expPolar p)), Φ ((Bn n).u ((D.inp.W x n).symm (expPolar p)))) : Tgt N) - stdEnd (loopR (Φ ∘ γ.1)) (sgn b * R.1.T) (sgnK b R.1.k) c k p‖ ≤
        M * (Real.exp (-(μ * p.1)) + Real.exp (-(μ * ((v n).1 - p.1)))) := by
  have hpi := Real.pi_pos
  have hx : x.1 ∈ B.punct := hb.elim (fun h => Or.inl h.1) fun h => Or.inr h.1
  have C := D.neck x
  have hl := tendsto_length C.lim hv
  have hmem : ∀ᶠ n in 𝒰, ∀ p : ℝ × ℝ, p.1 ∈ Ioo 0 (v n).1 → expPolar p ∈ neckTarget (D.inp.c x n) := by
    filter_upwards [hv] with n hn p hp
    refine expPolar_mem hp.1 (Or.inr ?_)
    rw [← hn, GWMemoir.norm_expPolar, Real.exp_lt_exp]; nlinarith [hp.2]
  -- the other side
  have hx' : (partner x).1 ∈ B.punct := by
    rcases S.iface_of_mem_punct hx with h | h
    · exact Or.inr (Or.inr ⟨_, h⟩)
    · exact Or.inl (Or.inr ⟨_, h⟩)
  obtain ⟨b', hb'⟩ := BuildingData.IsPubBuilding.exists_isSign hx'
  obtain ⟨R', -, γ', -, hE'⟩ := S.pub.exists_orbit hm δ hb' (S.isHolChart_disc (partner x))
  obtain ⟨L, s₀, hs₀, hL⟩ := (S.cylLim_neck D (partner x)).exists_ds hE' hΦ
  refine (S.cylLim_neck D x).exists_decay_neck hm δ hγ hE hΦ (A := A) (L₀ := L) (S₀ := s₀) hl ?_ ?_ (fun s hs => ?_) fun U hU hγU => ?_
  · filter_upwards [hmem, C.side.hol, C.side.target, S.neck_free C] with n a1 a2 a3 a4
    exact (S.pub_n n).isJCyl_neck a2 fun p hp => ⟨by rw [a3]; exact a1 p hp, (a4 _ (a1 p hp) (expPolar_ne_zero p)).1⟩
  · filter_upwards [hmem, C.side.hol, C.side.target, S.neck_free C] with n a1 a2 a3 a4 s₁ s₂ τ h1 h2
    exact ((S.pub_n n).area_neck_le a2 (fun p hp => ⟨by rw [a3]; exact a1 p hp, (a4 _ (a1 p hp) (expPolar_ne_zero p)).1⟩) hm δ (fun p hp => (a4 _ (a1 p hp) (expPolar_ne_zero p)).2) (fun s hs => ⟨h1.trans hs.1, hs.2.trans h2⟩) τ).trans (hA n)
  · filter_upwards [hL s hs, C.polar_eq, hv, hl.eventually_gt_atTop s] with n a1 a2 a3 a4 t
    have hs0 : 0 < s := hs₀.trans_le hs
    set g : ℝ × ℝ → ℝ := fun p => (Bn n).a ((D.inp.W (partner x) n).symm (expPolar p)) with hg
    have h1 : (fun p => (Bn n).a ((D.inp.W x n).symm (expPolar p))) =ᶠ[𝓝 ((v n).1 - s, t)] fun p => g (v n - p) := by
      have h2 : {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < (v n).1} ∈ 𝓝 ((v n).1 - s, t) := ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)).mem_nhds ⟨by change 0 < (v n).1 - s; linarith, by change (v n).1 - s < (v n).1; linarith⟩
      filter_upwards [h2] with p hp
      rw [a2 (v n) a3 p hp.1 hp.2]
    rw [h1.fderiv_eq, fderiv_reflect]
    have e : v n - ((v n).1 - s, t) = (s, (v n).2 - t) := Prod.ext (by simp) (by simp)
    rw [e, _root_.neg_apply, abs_neg]
    exact a1 _
  · obtain ⟨σ, hσ, h1⟩ := S.neck_mem hm δ D hx hR hγ hU hγU
    refine ⟨σ, ?_⟩
    filter_upwards [h1, hv] with n a1 a2 p hp hp'
    refine a1 p hp (Or.inr ?_)
    rw [← a2, GWMemoir.norm_expPolar, ← Real.exp_add, Real.exp_le_exp]; nlinarith

/-- **The shifts of two consecutive floors of `B` in the same floor of `B_n` move apart.** -/
theorem s_succ (hm : 2 ≤ m) (δ : WeightSequence J) (D : P.Deg 𝒟 F 𝒰) {A : ℝ} (hA : ∀ n, (NodedSurface.ofNodal (Z n)).surfaceIntegral (pullOm H.om (Bn n).u) ≤ A) {j : ℕ} (hj : j < B.top) (hg : P.g (j + 1) = P.g j) :
    Tendsto (fun n => P.s (j + 1) n - P.s j n) 𝒰 atTop := by
  obtain ⟨x, hi, hxj⟩ := S.pub.exists_iface hj
  have hx : x.1 ∈ B.punct := Or.inl (Or.inr ⟨_, hi⟩)
  have hb : B.IsSign x.1 (sgn true) := Or.inl ⟨Or.inr ⟨_, hi⟩, sgn_true⟩
  obtain ⟨R, hR, γ, hγ, hE⟩ := S.pub.exists_orbit hm δ hb (S.isHolChart_disc x)
  obtain ⟨N, Φ, hΦ⟩ := (inferInstance : HasProperEmbedding E Q).exists_emb
  have hgl := S.glue hm δ D hA hi (by rw [hxj]; exact hg)
  have C := D.neck x
  have hv0 : ∀ n, ∃ v : ℝ × ℝ, D.inp.c x n ≠ 0 → expPolar v = D.inp.c x n := fun n => by
    by_cases h : D.inp.c x n = 0
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨p, hp, -⟩ := GWMemoir.exists_expPolar_eq h; exact ⟨p, fun _ => hp⟩
  choose v hv' using hv0
  have hv : ∀ᶠ n in 𝒰, expPolar (v n) = D.inp.c x n := hgl.mono fun n hn => hv' n hn.2
  have hl := tendsto_length C.lim hv
  obtain ⟨μ, hμ, S₁, M, hM, hdec⟩ := S.neck_decay hm δ D hA hb hR hγ hE hΦ hv
  set s₁ : ℝ := max S₁ 0 + 1 with hs₁
  have hs₁0 : 0 < s₁ := by positivity
  have hs₁1 : S₁ < s₁ := (le_max_left _ _).trans_lt (lt_add_one _)
  have h1 := (S.cylLim_neck D x).lim_a (s₁, 0) hs₁0 (fun _ => (s₁, 0)) tendsto_const_nhds
  have h2 := (S.cylLim_neck D (partner x)).lim_a (s₁, 0) hs₁0 (fun _ => (s₁, 0)) tendsto_const_nhds
  rw [hxj] at h1
  rw [show B.floor (partner x).1 = j + 1 by rw [← hxj]; exact hi.2] at h2
  set α := B.a (𝒟.pt x (expPolar (s₁, 0)))
  set β := B.a (𝒟.pt (partner x) (expPolar (s₁, 0)))
  have hT := R.1.T_pos
  have h3 : Tendsto (fun n => R.1.T * ((v n).1 - 2 * s₁) - (4 * M + 2 + |α| + |β|)) 𝒰 atTop :=
    tendsto_atTop_add_const_right _ _ ((tendsto_atTop_add_const_right _ _ hl).const_mul_atTop hT)
  refine tendsto_atTop_mono' _ ?_ h3
  filter_upwards [Metric.tendsto_nhds.1 h1 1 one_pos, Metric.tendsto_nhds.1 h2 1 one_pos, hdec, hv, C.polar_eq, hl.eventually_gt_atTop (2 * s₁)] with n b1 b2 ⟨c, k, b3⟩ b4 b5 b6
  have e1 : ∀ p : ℝ × ℝ, S₁ < p.1 → p.1 < (v n).1 - S₁ → 0 ≤ p.1 → p.1 ≤ (v n).1 → |(Bn n).a ((D.inp.W x n).symm (expPolar p)) - (R.1.T * p.1 + c)| ≤ 2 * M := fun p hp hp' h0 h0' => by
    have h4 := (norm_fst_le (E := ℝ) (F := RN N) _).trans (b3 p hp hp')
    rw [Real.norm_eq_abs] at h4
    have h6 : (((((Bn n).a ((D.inp.W x n).symm (expPolar p)), Φ ((Bn n).u ((D.inp.W x n).symm (expPolar p)))) : Tgt N) - stdEnd (loopR (Φ ∘ γ.1)) (sgn true * R.1.T) (sgnK true R.1.k) c k p : Tgt N)).1 = (Bn n).a ((D.inp.W x n).symm (expPolar p)) - (R.1.T * p.1 + c) := by
      change _ - (sgn true * R.1.T * p.1 + c) = _
      rw [sgn_true, one_mul]
    rw [h6] at h4
    refine h4.trans ?_
    have h7 : Real.exp (-(μ * p.1)) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
    have h8 : Real.exp (-(μ * ((v n).1 - p.1))) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
    nlinarith
  have e2 := e1 (s₁, 0) hs₁1 (by change s₁ < _; linarith) hs₁0.le (by change s₁ ≤ _; linarith)
  have e3 := e1 (v n - (s₁, 0)) (by change S₁ < (v n).1 - s₁; linarith) (by change (v n).1 - s₁ < _; linarith) (by change 0 ≤ (v n).1 - s₁; linarith) (by change (v n).1 - s₁ ≤ _; linarith)
  rw [b5 (v n) b4 (v n - (s₁, 0)) (by change 0 < (v n).1 - s₁; linarith) (by change (v n).1 - s₁ < (v n).1; linarith), sub_sub_cancel] at e3
  rw [Real.dist_eq, abs_lt] at b1 b2
  rw [abs_le] at e2 e3
  simp only [Prod.fst_sub] at e3
  nlinarith [b1.1, b1.2, b2.1, b2.2, e2.1, e2.2, e3.1, e3.2, le_abs_self α, neg_abs_le α, le_abs_self β, neg_abs_le β]

end Setup

end PubLim

end SFT
