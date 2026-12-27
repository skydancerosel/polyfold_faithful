import SFT.Building.ConvergesNeckNode
import SFT.Building.GluedMatch
import SFT.Building.BuildingTransitions

/-!
# The convergence of holomorphic buildings, in the coordinates of a family

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), 7.3, 9.1 and 10.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*
(arXiv 1808.07147), Lecture 10 and 17.1.

Let the `J̃`-holomorphic buildings `B_n`, with bounded `ω`-area, converge to `B`, and let `𝓕` be a family of domains for `B` in whose coordinates the domains of the `B_n` are given.

* `DomRep.exists_twists`: the twists `ϑ_n → ϑ(v₀)` at the interfaces.
* `DomRep.eventually_match_rays`: at the interfaces which are not glued, the maps of the `B_n` have the same limits along the rays `t = 0` and `t = ϑ_n`.
* **`DomRep.nonempty_famConv`**: the `B_n` converge to `B` in the coordinates of `𝓕`: the parameters, the maps on the core, and the asymptotic constants and the remainders at all interfaces, nodal pairs and
  free punctures, on the whole necks and half-cylinders, in the weighted norms.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {I : Type} [Fintype I] {X : I → NodalSurface 0}
  {𝒟 : ∀ c, SmallDiskStructure (X c)} {B : BuildingData H (NodedSurface.sigma X)} {P₁ F₀ : Set (NodedSurface.sigma X).S}
  {J : H.CompatibleJ} {δ : WeightSequence J} {N : ℕ}

/-- The two functions are used only on the neck. -/
theorem IsIfaceVal.congr_neck {β : ℝ → ℝ} {o : WOrbitRN N} {γ₀ : AddCircle (1 : ℝ) → RN N} {r : ℝ} {P : W4} {h : (WeightedOrbit.sc o) 0} {vx vy vx' vy' : ℂ → Tgt N} (H : IsIfaceVal β o γ₀ r P h vx vy)
    (h1 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → (0 < r → p.1 < glLength (parGl o.T (r, P))) → vx' (expPolar p) = vx (expPolar p) ∧ vy' (expPolar p) = vy (expPolar p)) : IsIfaceVal β o γ₀ r P h vx' vy' where
  zero h0 p hp := by
    obtain ⟨a, b⟩ := h1 p hp fun h => absurd h0 h.ne'
    rw [a, b]; exact H.zero h0 p hp
  neck h0 p hp hp' := by rw [(h1 p hp fun _ => hp').1]; exact H.neck h0 p hp hp'
  rev h0 p hp hp' := by
    rw [(h1 p hp.le fun _ => hp').1, (h1 (glLength (parGl o.T (r, P)) - p.1, glTwist (parGl o.T (r, P)) - p.2) (sub_nonneg.2 hp'.le) fun _ => sub_lt_self _ hp).2]
    exact H.rev h0 p hp hp'

/-- An interface pair, as a nodal pair of a component. -/
theorem exists_iface_rep (z : IfacePair B) : ∃ (c : I) (x : General.nodalPts (X c)) (h : B.IsIface (inc X c x.1) (inc X c (partner x).1)), z = ⟨(_, _), h⟩ := by
  obtain ⟨⟨z, z'⟩, h⟩ := z
  obtain ⟨c, x, rfl, rfl⟩ := mem_nodes_sigma.1 h.1
  exact ⟨c, x, h, rfl⟩

theorem iface_rep_unique {c c' : I} {x : General.nodalPts (X c)} {x' : General.nodalPts (X c')} (h : inc X c x.1 = inc X c' x'.1) : ∃ e : c = c', e ▸ x = x' := by
  obtain ⟨e, h1⟩ := Sigma.mk.inj_iff.1 h
  subst e
  exact ⟨rfl, Subtype.ext (eq_of_heq h1)⟩

/-- A nodal pair away from the punctures lies inside a floor. -/
theorem FloorNode.floor_eq (hB : B.IsShape) (e : FloorNode B) : B.floor (nodeL e) = B.floor (nodeR e) := by
  rcases hB.floor_node _ _ (node_mem e) with h | h | h
  · exact h
  · exact absurd (Or.inl (Or.inr ⟨_, h⟩)) (nodeL_notMem e)
  · exact absurd (Or.inr (Or.inr ⟨_, h⟩)) (nodeL_notMem e)

namespace DomRep

variable {𝒰 : Ultrafilter ℕ} {Z : ℕ → I → NodalSurface 0} {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))}
  {Λ : GeometricLim Φ B Bn} {𝓕 : BuildingFamily B P₁ F₀} (R : DomRep Λ 𝓕)

/-- The parameters of the interfaces, of the nodal pairs and of the punctures lie in the domain of the glued buildings. -/
theorem eventually_glueDom {hB : B.IsBuilding 3 (δ.δ 0).δ} {v₀ : (ZSp δ hB N) 0} {a : ℕ → FloorNode B → ℂ} (ha : Tendsto a 𝒰 (𝓝 0)) {Pn : ℕ → NPar B} (hPn : Tendsto Pn 𝒰 (𝓝 (ZSp.par v₀))) :
    ∀ᶠ i in 𝒰, (𝓕.parPt (N := N) (hB := hB) (Λ.par i) (a i) (Pn i) (R.v i)).1 ∈ glueDom hB := by
  let p : ℕ → (𝓕.PSp N hB) 0 := fun i => 𝓕.parPt (Λ.par i) (a i) (Pn i) (R.v i)
  let v₁ : (ZSp δ hB N) 0 := ZSp.mk (ZSp.par v₀) 0
  have hp : Tendsto p 𝒰 (𝓝 (𝓕.pZero N hB v₁)) :=
    (Λ.tendsto_par.prodMk_nhds (ha.prodMk_nhds (hPn.prodMk_nhds tendsto_const_nhds))).prodMk_nhds R.v_lim
  have hg : ∀ᶠ i in 𝒰, (p i).1 ∈ glueOpen hB := hp.eventually (((isOpen_glueOpen hB).preimage continuous_fst).mem_nhds (mem_glueDom_of_zero rfl rfl).1)
  filter_upwards [hg, Λ.eventually_par] with i h1 h5 using ⟨h1, fun m => (h5 m).1⟩

/-- The points of the necks lie in the glued surfaces. -/
theorem eventually_polar_mem_dom (hB : B.IsShape) : ∀ᶠ i in 𝒰, ∀ z ∈ B.punct ∪ (NodedSurface.sigma X).nodalPts, ∀ p : ℝ × ℝ, 0 ≤ p.1 → ((R.cc i).at' z ≠ 0 → ‖(R.cc i).at' z‖ < ‖expPolar p‖) →
    (NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (R.cc i) := by
  filter_upwards [R.eventually_le_one] with i h z hz p hp h' using polar_mem_dom_of 𝓕.𝔅 hB h hz hp h'

/-- **The twists at the interfaces**, from the directions `d_n` of the parameters. -/
theorem exists_twists {hB : B.IsBuilding 3 (δ.δ 0).δ} {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} (hv : IsCenter 𝓕.𝔅 L v₀) {d : ∀ c, General.nodalPts (X c) → ℕ → ℂ} {d₀ : ∀ c, General.nodalPts (X c) → ℂ}
    (hd : ∀ c x, B.IsIface (inc X c x.1) (inc X c (partner x).1) → ‖d₀ c x‖ = 1 ∧ (∀ᶠ i in 𝒰, ‖d c x i‖ = 1) ∧ Tendsto (d c x) 𝒰 (𝓝 (d₀ c x)) ∧ (∀ᶠ i in 𝒰, (R.cc i c).at' x = ‖(R.cc i c).at' x‖ * d c x i) ∧
        ∀ w, w ∈ B.angle (inc X c x.1) (inc X c (partner x).1) ↔ ∃ r : ℝ, 0 < r ∧ dProd ((𝓕.𝔅.𝒟 c).chart x) ((𝓕.𝔅.𝒟 c).chart (partner x)) x.1 (partner x).1 w = r * d₀ c x) (z : IfacePair B) :
    ∃ ϑ : ℕ → ℝ, Tendsto ϑ 𝒰 (𝓝 ((ZSp.par v₀).1 z).2.2.2) ∧ ∀ᶠ i in 𝒰, ∀ c (x : General.nodalPts (X c)), inc X c x.1 = z.1.1 →
      d c x i = Complex.exp (-2 * Real.pi * ϑ i * Complex.I) ∧ (R.cc i c).at' x = ‖(R.cc i c).at' x‖ * Complex.exp (-2 * Real.pi * ϑ i * Complex.I) := by
  obtain ⟨c, x, h, rfl⟩ := exists_iface_rep z
  obtain ⟨h1, h2, h3, h4, h5⟩ := hd c x h
  set ϑ₀ := ((ZSp.par v₀).1 ⟨(inc X c x.1, inc X c (partner x).1), h⟩).2.2.2 with hϑ₀
  have e0 : d₀ c x = Complex.exp (-2 * Real.pi * ϑ₀ * Complex.I) := by
    obtain ⟨w, hw⟩ : ∃ w, w ∈ B.angle (inc X c x.1) (inc X c (partner x).1) := by
      obtain ⟨v, w, -, -, e⟩ := hB.angle_iface _ _ h
      rw [e]
      exact ⟨_, 1, 1, one_pos, one_pos, 0, rfl⟩
    obtain ⟨r, hr, e1⟩ := (h5 w).1 hw
    rw [← hv.2, 𝓕.𝔅.mem_angleOf_iff v₀ x h] at hw
    obtain ⟨r', hr', e2⟩ := hw
    rw [e1] at e2
    have e3 := congrArg norm e2
    have e4 : ‖Complex.exp (-2 * Real.pi * ϑ₀ * Complex.I)‖ = 1 := by
      rw [show (-2 * Real.pi * ϑ₀ * Complex.I : ℂ) = ((-2 * Real.pi * ϑ₀ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, h1, e4, Complex.norm_real, Complex.norm_real, mul_one, mul_one, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hr'.le] at e3
    subst e3
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') e2
  rw [e0] at h3
  obtain ⟨ϑ, hϑ, h6⟩ := exists_twist h2 h3
  refine ⟨ϑ, hϑ, ?_⟩
  filter_upwards [h4, h6] with i a1 a2 c' x' hx'
  obtain ⟨rfl, hxx⟩ := iface_rep_unique hx'
  obtain rfl : x' = x := hxx
  exact ⟨a2, a2 ▸ a1⟩

variable (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (Ang : AngleLim Φ B Bn) (hB : B.IsBuilding 3 (δ.δ 0).δ) (hBn : ∀ n, (Bn n).IsBuilding 3 (δ.δ 0).δ)
  (hh₀ : ∀ x ∉ B.punct, x ∉ (NodedSurface.sigma X).nodalPts → ∀ v, (NodedSurface.sigma X).tmap B.a B.u x ((NodedSurface.sigma X).j.J x v) = J.Jtilde (B.u x) ((NodedSurface.sigma X).tmap B.a B.u x v))
  (hh : ∀ n, ∀ x ∉ (Bn n).punct, x ∉ (NodedSurface.sigma (Z n)).nodalPts → ∀ v, (NodedSurface.sigma (Z n)).tmap (Bn n).a (Bn n).u x ((NodedSurface.sigma (Z n)).j.J x v) =
      J.Jtilde ((Bn n).u x) ((NodedSurface.sigma (Z n)).tmap (Bn n).a (Bn n).u x v))
  {A : ℝ} (hA : ∀ᶠ i in (𝒰 : Filter ℕ), (NodedSurface.sigma (Z i)).surfaceIntegral (pullOm H.om (Bn i).u) ≤ A)
  [CompactSpace Q] (hn : 2 ≤ n) (L : BaseLoops B N) {v₀ : (ZSp δ hB N) 0} (hv : IsCenter 𝓕.𝔅 L v₀)
include R h𝒰 Ang hBn hh₀ hh hA hn hv

set_option maxHeartbeats 1600000 in
/-- **The convergence in the coordinates of the family.** Let the `J̃`-holomorphic buildings `B_n`, with bounded `ω`-area, converge to `B`, with their domains in the coordinates of `𝓕`. Then the parameters, the
maps on the core, and the constants and remainders at all punctures and nodal pairs converge, in the norms of the space of buildings. -/
theorem nonempty_famConv {β : ℝ → ℝ} (hβ : IsCutoff β) : Nonempty (FamConv 𝓕 L β v₀ (𝒰 : Filter ℕ) fun i => (⟨_, Bn i, hBn i⟩ : Building H 3 (δ.δ 0).δ)) := by
  classical
  have : Finite (FreePunct B) := (hB.finite_neg.union hB.finite_pos).to_subtype
  obtain ⟨d, d₀, hd, hF⟩ := R.exists_fields h𝒰 Ang hBn hh₀ hh L hv
  choose ϑ hϑ hϑ' using fun z => R.exists_twists hv hd z
  have hat : ∀ i (z : IfacePair B), (R.cc i).at' z.1.2 = (R.cc i).at' z.1.1 := fun i z => ((R.cc i).at_eq_of_mem_nodes z.2.1).symm
  have hsp : ∀ z : IfacePair B, z.1.1 ∈ B.punct ∪ (NodedSurface.sigma X).nodalPts ∧ z.1.2 ∈ B.punct ∪ (NodedSurface.sigma X).nodalPts := fun z =>
    ⟨Or.inl (Or.inl (Or.inr ⟨_, z.2⟩)), Or.inl (Or.inr (Or.inr ⟨_, z.2⟩))⟩
  -- the coordinates at the interfaces, if the matching condition holds
  have hI : ∀ z : IfacePair B, (∀ᶠ i in (𝒰 : Filter ℕ), (R.cc i).at' z.1.1 = 0 → ∃ q, Tendsto (fun s : ℝ => R.cylU i z.1.1 (s, 0)) atTop (𝓝 q) ∧ Tendsto (fun s : ℝ => R.cylU i z.1.2 (s, ϑ z i)) atTop (𝓝 q)) →
      ∃ (P' : ℕ → W4) (h : ℕ → (WeightedOrbit.sc (ifaceOrb δ L hB z)) 0), Tendsto P' 𝒰 (𝓝 ((ZSp.par v₀).1 z)) ∧ Tendsto h 𝒰 (𝓝 (ifaceH 𝓕.𝔅 L hB z v₀)) ∧
      ∀ᶠ i in 𝒰, IsIfaceVal β (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (Λ.par i (ifaceIdx hB z)) (P' i) (h i) (fun ζ => R.readS L.emb i ((𝓕.𝔅.chart z.1.1).symm ζ))
          (fun ζ => R.readS L.emb i ((𝓕.𝔅.chart z.1.2).symm ζ)) ∧ (P' i).2.2.2 = ϑ z i ∧
        (R.cc i).at' z.1.1 = gluingConst (parGl (perOf B z.1.1) (Λ.par i (ifaceIdx hB z), P' i)) := by
    intro z hq
    have h1 := hϑ' z
    have h2 := hϑ z
    generalize ϑ z = ϑz at hq h1 h2 ⊢
    obtain ⟨c, x, h, rfl⟩ := exists_iface_rep z
    have e : ∀ i, (R.cc i).at' (inc X c x.1) = (R.cc i c).at' x := fun i => (R.cc i).at_mk x
    obtain ⟨P', h', a1, a2, a3⟩ := R.exists_iface_coords h𝒰 hB hBn hh₀ hh hA hn L hv h h2 (h1.mono fun i hi => (hi c x rfl).2) (hq.mono fun i hi h0 => hi ((e i).trans h0)) hβ
    exact ⟨P', h', a1, a2, a3.mono fun i hi => ⟨hi.1, hi.2.1, (e i).trans hi.2.2⟩⟩
  -- the hypothesis of the theorem on the fields
  have hcond : ∀ (P' : IfacePair B → ℕ → W4), (∀ z, ∀ᶠ i in (𝒰 : Filter ℕ), (P' z i).2.2.2 = ϑ z i ∧ (R.cc i).at' z.1.1 = gluingConst (parGl (perOf B z.1.1) (Λ.par i (ifaceIdx hB z), P' z i))) →
      ∀ᶠ i in 𝒰, ∀ c x (h : B.IsIface (inc X c x.1) (inc X c (partner x).1)),
          (R.cc i c).at' x = gluingConst (parGl (perOf B (inc X c x.1)) (Λ.par i (ifaceIdx hB ⟨(_, _), h⟩), P' ⟨(_, _), h⟩ i)) ∧
          ((R.cc i c).at' x = 0 → Complex.exp (-2 * Real.pi * (P' ⟨(_, _), h⟩ i).2.2.2 * Complex.I) = d c x i) := fun P' hP' => by
    filter_upwards [eventually_all.2 hP', eventually_all.2 hϑ'] with i h1 h2 c x h
    obtain ⟨a1, a2⟩ := h1 ⟨(_, _), h⟩
    refine ⟨((R.cc i).at_mk x).symm.trans a2, fun _ => ?_⟩
    rw [a1]; exact ((h2 ⟨(_, _), h⟩ c x rfl).1).symm
  -- the matching condition at the interfaces which are not glued
  have hmatch : ∀ᶠ i in (𝒰 : Filter ℕ), ∀ z : IfacePair B, (R.cc i).at' z.1.1 = 0 → ∃ q, Tendsto (fun s : ℝ => R.cylU i z.1.1 (s, 0)) atTop (𝓝 q) ∧ Tendsto (fun s : ℝ => R.cylU i z.1.2 (s, ϑ z i)) atTop (𝓝 q) := by
    have hP1 : ∀ z : IfacePair B, ∃ P' : ℕ → W4, Tendsto P' 𝒰 (𝓝 ((ZSp.par v₀).1 z)) ∧
        ∀ᶠ i in (𝒰 : Filter ℕ), (P' i).2.2.2 = ϑ z i ∧ (R.cc i).at' z.1.1 = gluingConst (parGl (perOf B z.1.1) (Λ.par i (ifaceIdx hB z), P' i)) := fun z => by
      by_cases h : ∀ᶠ i in (𝒰 : Filter ℕ), (R.cc i).at' z.1.1 = 0
      · refine ⟨fun i => (((ZSp.par v₀).1 z).1, ((ZSp.par v₀).1 z).2.1, ((ZSp.par v₀).1 z).2.2.1, ϑ z i), tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (hϑ z))), ?_⟩
        obtain ⟨c, x, hx, e⟩ := exists_iface_rep z
        have e1 : ∀ᶠ i in (𝒰 : Filter ℕ), Λ.par i (ifaceIdx hB z) = 0 := by
          filter_upwards [Λ.eventually_par, R.iface hx, h] with i h4 h5 h6
          have h7 : (R.cc i c).at' x = 0 := ((R.cc i).at_mk x).symm.trans (by subst e; exact h6)
          subst e
          exact (h4 _).2.1.2 (not_not.1 fun h8 => (h5.2 (not_not.1 h8)) h7)
        filter_upwards [h, e1] with i h1 h2
        refine ⟨rfl, ?_⟩
        rw [h1, h2, eq_comm, gluingConst_eq_zero_iff]
        exact (orbitGluing_eq_zero_iff (lengthDomain_subset_rhoDomain (perOf_pos _) (zero_mem_lengthDomain _ _)) _).2 rfl
      · obtain ⟨P', h', a1, _, a3⟩ := hI z ((Ultrafilter.eventually_not.2 h).mono fun i a b => absurd b a)
        exact ⟨P', a1, a3.mono fun i h => h.2⟩
    choose P' hP' hP'' using hP1
    have hPn : Tendsto (fun i => ((fun z => P' z i, (ZSp.par v₀).2) : NPar B)) 𝒰 (𝓝 (ZSp.par v₀)) := (tendsto_pi_nhds.2 hP').prodMk_nhds tendsto_const_nhds
    obtain ⟨a, a', u', -, -, ha, hiso, hread, -⟩ := hF _ hPn (hcond P' hP'')
    filter_upwards [hiso, hread, R.eventually_glueDom ha hPn, eventually_all.2 hP'', R.eventually_polar_mem_dom hB.isShape] with i ⟨hb, _⟩ ⟨h1, h2⟩ h3 h4 h5 z h0
    obtain ⟨q, q1, q2⟩ := 𝓕.gluedData_match h3 hb z (h1 ▸ h0)
    refine ⟨q, q1.congr' ?_, ?_⟩
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      have h6 := h2 _ (h5 z.1.1 (hsp z).1 (s, 0) hs fun h => absurd h0 h)
      exact L.embedding.injective (congrArg Prod.snd (h6.trans (R.readS_strip hB.isShape (hsp z).1 L.emb i hs)))
    · rw [← (h4 z).1]
      refine q2.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      have h6 := h2 _ (h5 z.1.2 (hsp z).2 (s, (P' z i).2.2.2) hs fun h => absurd ((hat i z).trans h0) h)
      exact L.embedding.injective (congrArg Prod.snd (h6.trans (R.readS_strip hB.isShape (hsp z).2 L.emb i hs)))
  -- the coordinates
  choose P' hi hP' hi_lim hP'' using fun z => hI z (hmatch.mono fun i h => h z)
  choose cf hf hcf hf_lim hfree using fun z => R.exists_free_coords h𝒰 hB hBn hh₀ hh hA hn L hv z
  have hPn : Tendsto (fun i => ((fun z => P' z i, fun z => cf z i) : NPar B)) 𝒰 (𝓝 (ZSp.par v₀)) := (tendsto_pi_nhds.2 hP').prodMk_nhds (tendsto_pi_nhds.2 hcf)
  obtain ⟨a, a', u', core, core₀, ha, hiso, hread, hcore, hcore1, hcore2⟩ := hF _ hPn (hcond P' fun z => (hP'' z).mono fun i h => h.2)
  have haa : ∀ᶠ i in (𝒰 : Filter ℕ), ∀ e : FloorNode B, gluingConst (a i e) = (R.cc i).at' (nodeL e) := by
    filter_upwards [hread, R.eventually_glueDom ha hPn] with i h1 h2 e
    rw [← h1.1, gluePar_at_nodes h2 (node_mem e), node_mk e, glPar_node]
    rfl
  choose b hn' hb_lim hn_lim hnode using fun e : FloorNode B => R.exists_node_coords h𝒰 hB hBn hh₀ hh L hv (node_mem e) (nodeL_notMem e) (e.floor_eq hB.isShape) (tendsto_pi_nhds.1 ha e) (haa.mono fun i h => h e) hβ
  refine ⟨{
    r := Λ.par
    a := a
    P := fun i => (fun z => P' z i, fun z => cf z i)
    v := R.v
    r_nonneg := Λ.eventually_par.mono fun i h m => (h m).1
    r_lim := Λ.tendsto_par
    a_lim := ha
    P_lim := hPn
    v_lim := R.v_lim
    a' := a'
    u' := u'
    iso := hiso
    core := core
    core₀ := core₀
    core_lim := hcore
    core_eq := hcore1
    core₀_eq := hcore2
    hi := fun i z => hi z i
    hi_lim := hi_lim
    iface := ?_
    hn := fun i e => (b e i, hn' e i)
    hn_lim := fun e => (hb_lim e).prodMk_nhds (hn_lim e)
    node := ?_
    node_zero := ?_
    hf := fun i z => hf z i
    hf_lim := hf_lim
    free := ?_ }⟩
  · filter_upwards [hread, eventually_all.2 hP'', R.eventually_polar_mem_dom hB.isShape, Λ.eventually_par] with i h1 h2 h3 h4 z
    obtain ⟨b1, -, b2⟩ := h2 z
    have key : ∀ p : ℝ × ℝ, 0 ≤ p.1 → (0 < Λ.par i (ifaceIdx hB z) → p.1 < glLength (parGl (ifaceOrb δ L hB z).T (Λ.par i (ifaceIdx hB z), P' z i))) → (R.cc i).at' z.1.1 ≠ 0 → ‖(R.cc i).at' z.1.1‖ < ‖expPolar p‖ := fun p hp h5 h0 => by
      have h6 : parGl (perOf B z.1.1) (Λ.par i (ifaceIdx hB z), P' z i) ≠ 0 := fun h => h0 (b2.trans (gluingConst_eq_zero_iff.2 h))
      have h7 : 0 < Λ.par i (ifaceIdx hB z) := (h4 _).1.lt_of_ne' fun h => h6 (by
        rw [h]; exact (orbitGluing_eq_zero_iff (lengthDomain_subset_rhoDomain (perOf_pos _) (zero_mem_lengthDomain _ _)) _).2 rfl)
      have h8 : p.1 < glLength (parGl (perOf B z.1.1) (Λ.par i (ifaceIdx hB z), P' z i)) := h5 h7
      rw [b2, gluingConst_eq h6, GWMemoir.norm_expPolar, GWMemoir.norm_expPolar]
      exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
    refine b1.congr_neck fun p hp h5 => ⟨h1.2 _ (h3 _ (hsp z).1 p hp (key p hp h5)), h1.2 _ (h3 _ (hsp z).2 p hp ?_)⟩
    rw [hat i z]; exact key p hp h5
  · filter_upwards [hread, eventually_all.2 hnode, R.eventually_polar_mem_dom hB.isShape, haa] with i h1 h2 h3 h4 e p hp h5
    have hL : nodeL e ∈ B.punct ∪ (NodedSurface.sigma X).nodalPts := Or.inr ⟨_, e.2.1, nodeL_mem e⟩
    have hR : nodeR e ∈ B.punct ∪ (NodedSurface.sigma X).nodalPts := Or.inr ⟨_, e.2.1, nodeR_mem e⟩
    have key : (R.cc i).at' (nodeL e) ≠ 0 → ‖(R.cc i).at' (nodeL e)‖ < ‖expPolar p‖ := fun h0 => by
      have h6 : a i e ≠ 0 := fun h => h0 ((h4 e).symm.trans (gluingConst_eq_zero_iff.2 h))
      have h8 := h5 h6
      rw [← h4 e, gluingConst_eq h6, GWMemoir.norm_expPolar, GWMemoir.norm_expPolar]
      exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
    obtain ⟨c1, c2⟩ := (h2 e).1 p hp h5
    refine ⟨(h1.2 _ (h3 _ hL p hp key)).trans c1, (h1.2 _ (h3 _ hR p hp ?_)).trans c2⟩
    rw [← (R.cc i).at_eq_of_mem_nodes (node_mem e)]; exact key
  · filter_upwards [hread, eventually_all.2 hnode, haa] with i h1 h2 h4 e h0
    have h5 := mem_core_of_nodes (𝒟 := 𝓕.𝔅.𝒟) (node_mem e) ((h4 e).symm.trans (gluingConst_eq_zero_iff.2 h0))
    obtain ⟨c1, c2⟩ := (h2 e).2 h0
    exact ⟨(h1.2 _ (MultiDisks.core_subset_dom h5.1)).trans c1, (h1.2 _ (MultiDisks.core_subset_dom h5.2)).trans c2⟩
  · filter_upwards [hread, eventually_all.2 hfree, R.eventually_polar_mem_dom hB.isShape] with i h1 h2 h3 z p hp
    have hz : z.1 ∈ B.punct := z.2.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h)
    have hc0 : (R.cc i).at' z.1 = 0 := dif_neg fun h => disjoint_left.1 hB.free_nodal (z.2.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 h)
    exact (h1.2 _ (h3 _ (Or.inl hz) p hp fun h => absurd hc0 h)).trans (h2 z p hp)

end DomRep

end SFT
