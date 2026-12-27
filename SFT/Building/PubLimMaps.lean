import SFT.Building.PubLimFloor
import SFT.Building.PubBuildingIff
import SFT.Building.BuildingLimits

/-!
# Convergence of the maps on the necks

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 7.3.  `B_n → B` in the sense of `PubLim`.  The convergence `u_n → u` is uniform off the punctures and the nodal points, so it extends to the
necks.

* `BuildingData.IsPubBuilding.exists_orbit`: the asymptotics at a puncture in any holomorphic coordinate.
* `PubLim.Setup`: the hypotheses, for all `n`.
* `PubLim.Setup.u_nbhd`: a test function on the values of `u_n` on the neighbourhood of a neck.
* `PubLim.Setup.floor_near`, `PubLim.Setup.punct_near`, `PubLim.Setup.u_near`, `PubLim.Setup.u_punct`.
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

theorem PubMap.pt_mem_limC {X Z : NodalSurface 0} {gl : X.S → X.S → Prop} {Γ : X.S → X.S → Circle → Z.S} {pt : X.S → Z.S} {x : General.nodalPts X} (hx : ¬ gl x.1 (partner x).1) : pt x.1 ∈ range (PubMap.limC gl Γ pt x) := by
  rw [PubMap.limC_of_not hx]; exact ⟨1, rfl⟩

/-! ## 1. The asymptotics at a puncture -/

theorem norm_expPolar_eq (p : ℝ × ℝ) : ‖expPolar p‖ = Real.exp (-2 * Real.pi * p.1) := GWMemoir.norm_expPolar p

namespace BuildingData.IsPubBuilding

variable [T2Space Q] [CompactSpace Q] {X : NodedSurface} {B : BuildingData H X}

/-- **The asymptotics at a puncture**, in any holomorphic coordinate. -/
theorem exists_orbit (hB : B.IsPubBuilding J) (hm : 2 ≤ m) (δ : WeightSequence J) {x : X.S} {b : Bool} (hx : B.IsSign x (sgn b)) {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) :
    ∃ P : orbits H, B.orbit x = some P ∧ ∃ γ ∈ P.1.reps, EndLimit b P.1 γ.1 (fun p => B.a (X.polar φ p)) (fun p => B.u (X.polar φ p)) := by
  have hp : x ∈ B.punct := hx.elim (fun h => Or.inl h.1) fun h => Or.inr h.1
  obtain ⟨P, hP⟩ : ∃ P : orbits H, B.orbit x = some P := Option.ne_none_iff_exists'.1 fun h => (hB.orbit_none x).1 h hp
  have h1 : PubEnd X H b P.1 B.a B.u x := by
    cases b
    · rcases hx with ⟨-, h⟩ | ⟨h, -⟩
      · norm_num [sgn_false] at h
      · exact hB.end_neg x h P hP
    · rcases hx with ⟨h, -⟩ | ⟨-, h⟩
      · exact hB.end_pos x h P hP
      · norm_num [sgn_true] at h
  have h2 := h1.hasEnd hm P.2 (hB.eventually_cylHol x) ((δ.δ 0).admissible P) ((δ.δ 0).lt _)
  obtain ⟨γ, hγ, h3⟩ := exists_endLimit hm P.2 (hB.eventually_cylHol x) ((δ.δ 0).admissible P) ((δ.δ 0).lt _) h2 hφ
  exact ⟨P, hP, γ, hγ, h3⟩

omit [T2Space Q] [CompactSpace Q] in
theorem exists_isSign {x : X.S} (h : x ∈ B.punct) : ∃ b, B.IsSign x (sgn b) := by
  rcases h with h | h
  · exact ⟨true, Or.inl ⟨h, sgn_true⟩⟩
  · exact ⟨false, Or.inr ⟨h, sgn_false⟩⟩

/-- **Near a puncture `u` is near the periodic orbit.** -/
theorem exists_disc_mem (hB : B.IsPubBuilding J) (hm : 2 ≤ m) (δ : WeightSequence J) {x : X.S} (hx : x ∈ B.punct) {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) {P : orbits H} (hP : B.orbit x = some P) {γ : EmbeddedLoop E Q}
    (hγ : γ ∈ P.1.reps) {U : Set Q} (hU : IsOpen U) (hγU : range γ.1 ⊆ U) : ∃ κ, 0 < κ ∧ ∀ z, 0 < ‖z‖ → ‖z‖ < κ → B.u (φ.symm z) ∈ U := by
  obtain ⟨b, hb⟩ := exists_isSign hx
  obtain ⟨P', hP', γ', hγ', h1⟩ := hB.exists_orbit hm δ hb hφ
  obtain rfl : P = P' := Option.some.inj (hP.symm.trans hP')
  obtain ⟨N, Φ, hΦ⟩ := (inferInstance : HasProperEmbedding E Q).exists_emb
  obtain ⟨c, hc⟩ := (PeriodicOrbit.mem_reps_iff _ hγ).1 hγ'
  obtain ⟨S, hS⟩ := h1.exists_mem hΦ hU fun t => by rw [hc]; exact hγU (mem_range_self _)
  refine ⟨Real.exp (-2 * Real.pi * S), Real.exp_pos _, fun z h2 h3 => ?_⟩
  obtain ⟨p, hp, -⟩ := GWMemoir.exists_expPolar_eq (norm_pos_iff.1 h2)
  rw [← hp, norm_expPolar_eq, Real.exp_lt_exp] at h3
  have h4 := hS p.1 (by nlinarith [Real.pi_pos]) p.2
  rw [← hp]; exact h4

end BuildingData.IsPubBuilding

/-! ## 2. The hypotheses -/

variable {X : NodalSurface 0} {Z : ℕ → NodalSurface 0} {B : BuildingData H (NodedSurface.ofNodal X)} {Bn : ∀ n, BuildingData H (NodedSurface.ofNodal (Z n))}

namespace PubLim

/-- **The hypotheses for all `n`**: the discs avoid the free special points, the buildings are published buildings, and the conditions of `PubLim` which hold for large `n` hold for all `n`. -/
structure Setup (P : PubLim (Zn := fun n => NodedSurface.ofNodal (Z n)) B Bn) (J : H.CompatibleJ) (𝒟 : SmallDiskStructure X) (F : Set X.S) (l : SphereScale) (𝒰 : Ultrafilter ℕ) : Prop where
  w : WideDisks P.χ 𝒟 F l
  finite_F : F.Finite
  E_sub : P.E ⊆ F
  free_sub : B.neg ∪ B.mark ∪ B.pos ⊆ F
  le : (𝒰 : Filter ℕ) ≤ atTop
  map : ∀ n, PubMap B (Bn n) P.χ P.r (P.φ n) (P.gl n) (P.Γ n) (P.pt n)
  floor_eq : ∀ n, ∀ q ∉ General.nodalPts X, (Bn n).floor (P.φ n q) = P.g (B.floor q)
  top_eq : ∀ n, (Bn n).top = P.g B.top
  pub : B.IsPubBuilding J
  pub_n : ∀ n, (Bn n).IsPubBuilding J

variable {P : PubLim (Zn := fun n => NodedSurface.ofNodal (Z n)) B Bn} {𝒟 : SmallDiskStructure X} {F : Set X.S} {l : SphereScale} {𝒰 : Ultrafilter ℕ}

/-- The neighbourhoods of the neck at `x` for the map `φ_n`. -/
abbrev nb (P : PubLim (Zn := fun n => NodedSurface.ofNodal (Z n)) B Bn) (𝒟 : SmallDiskStructure X) (n : ℕ) (x : General.nodalPts X) (κ : ℝ) : Set (Z n).S := PubMap.nbhd (P.φ n) (P.gl n) (P.Γ n) (P.pt n) 𝒟 x κ

theorem Deg.near_iff (D : P.Deg 𝒟 F 𝒰) {t : ∀ n, (Z n).S} {x : X.S} : Near D.inp.degeneration t x ↔ (x ∉ General.nodalPts X ∧ ∃ q' : ℕ → X.S, Tendsto q' 𝒰 (𝓝 x) ∧ ∀ᶠ n in 𝒰, t n = P.φ n (q' n)) ∨
    ∃ h : x ∈ General.nodalPts X, ∀ κ, 0 < κ → ∀ᶠ n in 𝒰, t n ∈ P.nb 𝒟 n ⟨x, h⟩ κ := by
  have h1 : (∃ h : x ∈ General.nodalPts X, D.inp.degeneration.Esc ⟨x, h⟩ t) ↔ ∃ h : x ∈ General.nodalPts X, ∀ κ, 0 < κ → ∀ᶠ n in 𝒰, t n ∈ P.nb 𝒟 n ⟨x, h⟩ κ := exists_congr fun h => by
    have := (D.inp.A_esc ⟨x, h⟩ t).symm
    simp only [D.A_eq] at this
    exact this
  rw [Near, h1]
  refine or_congr ?_ Iff.rfl
  show (_ ∧ _) ↔ _
  rw [D.φ_eq]

namespace Setup

variable (S : P.Setup J 𝒟 F l 𝒰)
include S

theorem finite_nodal : Finite (General.nodalPts X) := (General.finite_nodalPts X).to_subtype

/-- The special points outside the discs are free. -/
theorem notMem_punct {x : General.nodalPts X} {z : ℂ} (h0 : 0 < ‖z‖) (h1 : ‖z‖ ≤ 16) : 𝒟.pt x z ∉ B.punct := fun h => by
  rcases B.punct_subset_special h with h | h
  · exact S.w.notMem x z h1 (S.free_sub h)
  · exact S.w.notMem_nodal h0 h1 h

/-- **The values of `u_n` on the neighbourhood of a neck**, for a test function `f`. -/
theorem u_nbhd (x : General.nodalPts X) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 16) {f : Q → ℝ} (hf : Continuous f) {v ε : ℝ} (hε : 0 < ε) (h1 : ∀ z, 0 < ‖z‖ → ‖z‖ < κ → |f (B.u (𝒟.pt x z)) - v| ≤ ε)
    (h2 : (∀ᶠ n in 𝒰, P.gl n x.1 (partner x).1) → ∀ z, 0 < ‖z‖ → ‖z‖ < κ → |f (B.u (𝒟.pt (partner x) z)) - v| ≤ ε) :
    ∀ᶠ n in 𝒰, ∀ t ∈ P.nb 𝒟 n x κ, t ∉ (Bn n).punct → |f ((Bn n).u t) - v| ≤ 3 * ε := by
  have h3 : ∀ᶠ n in 𝒰, P.gl n x.1 (partner x).1 → ∀ z, 0 < ‖z‖ → ‖z‖ < κ → |f (B.u (𝒟.pt (partner x) z)) - v| ≤ ε := by
    rcases 𝒰.em fun n => P.gl n x.1 (partner x).1 with h | h
    · exact Eventually.of_forall fun n _ => h2 h
    · exact h.mono fun n hn h' => absurd h' hn
  filter_upwards [S.le (P.u_lim f hf ε hε), h3] with n a1 a2 t ht htp
  have a3 : ContinuousAt (fun s => f ((Bn n).u s)) t := hf.continuousAt.comp ((S.pub_n n).smooth_u t htp).continuousAt
  have a4 : {s | |f ((Bn n).u s) - f ((Bn n).u t)| < ε} ∈ 𝓝 t := by
    have := Metric.continuousAt_iff'.1 a3 ε hε
    exact this
  obtain ⟨y, hy, z, b1, b2, b3⟩ := (S.map n).exists_shadow S.w hκ ht a4
  have b4 : |f (B.u (𝒟.pt y z)) - v| ≤ ε := by
    rcases hy with rfl | ⟨hg, rfl⟩
    · exact h1 z b1 b2
    · exact a2 hg z b1 b2
  have b5 := a1 (𝒟.pt y z) (S.w.notMem_nodal b1 (b2.le.trans hκ1)) (S.notMem_punct b1 (b2.le.trans hκ1))
  have b3 : |f ((Bn n).u (P.φ n (𝒟.pt y z))) - f ((Bn n).u t)| < ε := b3
  rw [abs_le] at *; rw [abs_lt] at b3
  constructor <;> linarith [b3.1, b3.2, b4.1, b4.2, b5.1, b5.2]

theorem g_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ B.top) : P.g i ≤ P.g j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj' ih => rcases P.g_succ j (by omega) with h | h <;> rw [h] <;> have := ih (by omega) <;> omega

theorem floor_near (D : P.Deg 𝒟 F 𝒰) {t : ∀ n, (Z n).S} {x : X.S} (h : Near D.inp.degeneration t x) : ∀ᶠ n in 𝒰, (Bn n).floor (t n) = P.g (B.floor x) := by
  rcases D.near_iff.1 h with ⟨hx, q', hq', ht⟩ | ⟨hx, ht⟩
  · have h1 : ∀ᶠ n in 𝒰, B.floor (q' n) = B.floor x := hq'.eventually ((S.pub.floor_const.isOpen_fiber _).mem_nhds rfl)
    have h2 : ∀ᶠ n in 𝒰, q' n ∉ General.nodalPts X := hq'.eventually ((General.finite_nodalPts X).isClosed.isOpen_compl.mem_nhds hx)
    filter_upwards [ht, h1, h2] with n a1 a2 a3
    rw [a1, S.floor_eq n _ a3, a2]
  · filter_upwards [ht 1 one_pos] with n hn
    exact (S.map n).floor_nbhd S.w (S.floor_eq n) S.pub.floor_const (S.pub_n n).floor_const (x := ⟨x, hx⟩) (by norm_num) hn

/-! ## 3. The punctures -/

/-- An interface pair at `x`, in one of the two orders. -/
theorem iface_of_mem_punct {x : General.nodalPts X} (h : x.1 ∈ B.punct) : B.IsIface x.1 (partner x).1 ∨ B.IsIface (partner x).1 x.1 := by
  have key : ∀ z, s(x.1, z) ∈ X.nodes → z = (partner x).1 := fun z hz => congrArg Subtype.val (mem_nodes_iff (x := x) (y := ⟨z, (mem_nodalPts_of_mem_nodes hz).2⟩) |>.1 hz)
  have hf : x.1 ∉ B.neg ∪ B.mark ∪ B.pos := fun h' => disjoint_left.1 S.pub.free_nodal h' x.2
  rcases h with (h | ⟨z, h⟩) | (h | ⟨z, h⟩)
  · exact absurd (Or.inr h) hf
  · left; rw [← key z h.1]; exact h
  · exact absurd (Or.inl (Or.inl h)) hf
  · right; rw [← key z (Sym2.eq_swap (a := z) (b := x.1) ▸ h.1)]; exact h

theorem near_unique_free (D : P.Deg 𝒟 F 𝒰) {t : ∀ n, (Z n).S} {x p : X.S} (h : Near D.inp.degeneration t x) (hp : p ∉ General.nodalPts X) (ht : ∀ᶠ n in 𝒰, t n = P.φ n p) : x = p := by
  have h1 : D.inp.degeneration.Lim t p := ⟨hp, fun _ => p, tendsto_const_nhds, by rw [D.φ_eq]; exact ht⟩
  rcases h with h | ⟨hx, h⟩
  · exact D.inp.degeneration.lim_unique h h1
  · exact absurd h (D.inp.degeneration.not_lim_esc _ _ _ h1)

theorem near_unique_pt (D : P.Deg 𝒟 F 𝒰) {t : ∀ n, (Z n).S} {x : X.S} {y : General.nodalPts X} (h : Near D.inp.degeneration t x) (hg : ∀ᶠ n in 𝒰, ¬ P.gl n y.1 (partner y).1) (ht : ∀ᶠ n in 𝒰, t n = P.pt n y.1) : x = y.1 := by
  have h0 : ∀ κ, ∀ᶠ n in 𝒰, t n ∈ P.nb 𝒟 n y κ := fun κ => by
    filter_upwards [hg, ht] with n a1 a2
    refine Or.inr (Or.inl ?_)
    rw [a2]; exact PubMap.pt_mem_limC a1
  have h1 : Near D.inp.degeneration t y.1 := D.near_iff.2 (Or.inr ⟨y.2, fun κ _ => h0 κ⟩)
  rcases D.near_iff.1 h with h2 | ⟨hx, h2⟩
  · have h3 : D.inp.degeneration.Lim t x := by
      rcases h with h | ⟨h, -⟩
      · exact h
      · exact absurd h h2.1
    rcases h1 with h1 | ⟨hy, h1⟩
    · exact absurd y.2 (D.inp.degeneration.lim_notMem h1)
    · exact absurd h1 (D.inp.degeneration.not_lim_esc _ _ _ h3)
  · by_contra hne
    obtain ⟨n, a1, a2, a3⟩ := (hg.and ((h0 1).and (h2 1 one_pos))).exists
    exact disjoint_left.1 ((S.map n).nbhd_disjoint S.w (x := y) (y := ⟨x, hx⟩) (fun e => hne (congrArg Subtype.val e)) fun _ => a1) a2 a3

/-- **The punctures of `B_n` converge to punctures of `B`**, with the same sign: they are the images of the free punctures, or nodal points which are not glued. -/
theorem punct_near (D : P.Deg 𝒟 F 𝒰) {t : ∀ n, (Z n).S} {x : X.S} (h : Near D.inp.degeneration t x) (ht : ∀ᶠ n in 𝒰, t n ∈ (Bn n).punct) :
    (∃ ε, (ε = 1 ∨ ε = -1) ∧ B.IsSign x ε ∧ ∀ᶠ n in 𝒰, (Bn n).IsSign (t n) ε) ∧
      ((x ∉ General.nodalPts X ∧ ∀ᶠ n in 𝒰, t n = P.φ n x) ∨ ∃ hx : x ∈ General.nodalPts X, ∀ᶠ n in 𝒰, ¬ P.gl n x (partner ⟨x, hx⟩).1 ∧ t n = P.pt n x) := by
  have hfin := S.finite_nodal
  have hfree : ∀ (A : Set X.S), A.Finite → A ⊆ B.neg ∪ B.mark ∪ B.pos → (∀ᶠ n in 𝒰, t n ∈ P.φ n '' A) → x ∈ A ∧ x ∉ General.nodalPts X ∧ ∀ᶠ n in 𝒰, t n = P.φ n x := fun A hA hAs h1 => by
    have := hA.to_subtype
    obtain ⟨p, hp⟩ := exists_eventually_of_finite (𝒰 := 𝒰) (T := A) (p := fun n p => t n = P.φ n p.1) (h1.mono fun n ⟨p, hp, he⟩ => ⟨⟨p, hp⟩, he.symm⟩)
    have hpn : p.1 ∉ General.nodalPts X := fun h' => disjoint_left.1 S.pub.free_nodal (hAs p.2) h'
    obtain rfl := S.near_unique_free D h hpn hp
    exact ⟨p.2, hpn, hp⟩
  have hif : ∀ n, ∀ a b, (Bn n).IsIface a b → ∃ y : General.nodalPts X, ¬ P.gl n y.1 (partner y).1 ∧ P.pt n y.1 = a ∧ P.pt n (partner y).1 = b ∧ B.IsIface y.1 (partner y).1 := fun n a b hab =>
    (S.map n).iface_of S.w (g := P.g ∘ min B.top) (fun q hq => by rw [S.floor_eq n q hq, comp_apply, min_eq_right (S.pub.floor_le q)]) S.pub.floor_const (S.pub_n n).floor_const
      (fun i j hij => S.g_mono (min_le_min_left _ hij) (min_le_left _ _)) S.pub.floor_node hab
  rcases Ultrafilter.eventually_or.1 (ht.mono fun n h => (h : t n ∈ (Bn n).posAll ∨ t n ∈ (Bn n).negAll)) with h1 | h1
  · rcases Ultrafilter.eventually_or.1 (h1.mono fun n h => (h : t n ∈ (Bn n).pos ∨ ∃ z', (Bn n).IsIface (t n) z')) with h2 | h2
    · obtain ⟨a1, a2, a3⟩ := hfree B.pos S.pub.finite_pos subset_union_right (h2.mono fun n hn => by rw [(S.map n).pos_eq] at hn; exact hn)
      exact ⟨⟨1, Or.inl rfl, Or.inl ⟨Or.inl a1, rfl⟩, h2.mono fun n hn => Or.inl ⟨Or.inl hn, rfl⟩⟩, Or.inl ⟨a2, a3⟩⟩
    · obtain ⟨y, hy⟩ := exists_eventually_of_finite (𝒰 := 𝒰) (T := General.nodalPts X) (p := fun n y => ¬ P.gl n y.1 (partner y).1 ∧ P.pt n y.1 = t n ∧ B.IsIface y.1 (partner y).1) (h2.mono fun n ⟨z', hz'⟩ => by
        obtain ⟨y, b1, b2, b3, b4⟩ := hif n _ _ hz'; exact ⟨y, b1, b2, b4⟩)
      obtain rfl := S.near_unique_pt D h (hy.mono fun n hn => hn.1) (hy.mono fun n hn => hn.2.1.symm)
      exact ⟨⟨1, Or.inl rfl, Or.inl ⟨Or.inr ⟨_, hy.exists.choose_spec.2.2⟩, rfl⟩, h1.mono fun n hn => Or.inl ⟨hn, rfl⟩⟩, Or.inr ⟨y.2, hy.mono fun n hn => ⟨hn.1, hn.2.1.symm⟩⟩⟩
  · rcases Ultrafilter.eventually_or.1 (h1.mono fun n h => (h : t n ∈ (Bn n).neg ∨ ∃ z', (Bn n).IsIface z' (t n))) with h2 | h2
    · obtain ⟨a1, a2, a3⟩ := hfree B.neg S.pub.finite_neg (subset_union_left.trans subset_union_left) (h2.mono fun n hn => by rw [(S.map n).neg_eq] at hn; exact hn)
      exact ⟨⟨-1, Or.inr rfl, Or.inr ⟨Or.inl a1, rfl⟩, h2.mono fun n hn => Or.inr ⟨Or.inl hn, rfl⟩⟩, Or.inl ⟨a2, a3⟩⟩
    · obtain ⟨y, hy⟩ := exists_eventually_of_finite (𝒰 := 𝒰) (T := General.nodalPts X) (p := fun n y => ¬ P.gl n y.1 (partner y).1 ∧ P.pt n y.1 = t n ∧ B.IsIface (partner y).1 y.1) (h2.mono fun n ⟨z', hz'⟩ => by
        obtain ⟨y, b1, b2, b3, b4⟩ := hif n _ _ hz'
        exact ⟨partner y, by rw [partner_partner]; exact fun h' => b1 ((S.map n).gl_symm _ _ h'), b3, by rw [partner_partner]; exact b4⟩)
      obtain rfl := S.near_unique_pt D h (hy.mono fun n hn => hn.1) (hy.mono fun n hn => hn.2.1.symm)
      exact ⟨⟨-1, Or.inr rfl, Or.inr ⟨Or.inr ⟨_, hy.exists.choose_spec.2.2⟩, rfl⟩, h1.mono fun n hn => Or.inr ⟨hn, rfl⟩⟩, Or.inr ⟨y.2, hy.mono fun n hn => ⟨hn.1, hn.2.1.symm⟩⟩⟩

theorem mem_punct_of_near (D : P.Deg 𝒟 F 𝒰) {t : ∀ n, (Z n).S} {x : X.S} (h : Near D.inp.degeneration t x) (ht : ∀ᶠ n in 𝒰, t n ∈ (Bn n).punct) : x ∈ B.punct := by
  obtain ⟨⟨ε, -, h1, -⟩, -⟩ := S.punct_near D h ht
  exact h1.elim (fun h => Or.inl h.1) fun h => Or.inr h.1

/-! ## 4. The convergence of `u_n` -/

section Compact

variable [T2Space Q] [CompactSpace Q]

omit S in
/-- A test function for a closed set `K` in an open set `U`. -/
theorem exists_test {K U : Set Q} (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) : ∃ f : Q → ℝ, Continuous f ∧ (∀ y ∈ K, f y = 0) ∧ ∀ y, |f y - 0| ≤ 3 * (1 / 4) → y ∈ U := by
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed hK hU.isClosed_compl (disjoint_left.2 fun y hy hy' => hy' (hKU hy))
  refine ⟨f, f.continuous, fun y hy => hf0 hy, fun y hy => ?_⟩
  by_contra h'
  have : f y = 1 := hf1 h'
  rw [this] at hy; norm_num at hy

omit S [T2Space Q] [CompactSpace Q] in
theorem test_near (hB : B.IsPubBuilding J) {f : Q → ℝ} (hf : Continuous f) {x y : X.S} (hf0 : f (B.u x) = 0) (hy : y ∉ B.punct) (hyx : B.u y = B.u x) : ∀ᶠ q in 𝓝 y, |f (B.u q) - 0| ≤ 1 / 4 := by
  have h1 : ContinuousAt (fun q => |f (B.u q) - 0|) y := ((hf.continuousAt.comp (hB.smooth_u y hy).continuousAt).sub continuousAt_const).abs
  have h2 : |f (B.u y) - 0| < 1 / 4 := by rw [hyx, hf0]; norm_num
  exact h1.eventually (Iic_mem_nhds h2)

/-- **The neighbourhoods of a node inside a floor are mapped near its image.** -/
theorem exists_node_mem {x : General.nodalPts X} (hx : x.1 ∉ B.punct) {U : Set Q} (hU : IsOpen U) (hxU : B.u x.1 ∈ U) :
    ∃ κ, 0 < κ ∧ κ ≤ 1 ∧ ∀ᶠ n in 𝒰, ∀ t ∈ P.nb 𝒟 n x κ, t ∉ (Bn n).punct → (Bn n).u t ∈ U := by
  obtain ⟨f, hf, hf0, hU'⟩ := exists_test (isClosed_singleton (x := B.u x.1)) hU (singleton_subset_iff.2 hxU)
  have hf0 : f (B.u x.1) = 0 := hf0 _ rfl
  have hnode : B.IsNode x.1 (partner x).1 := by
    refine ⟨pair_mem x, ?_⟩
    rcases S.pub.floor_node _ _ (pair_mem x) with h1 | h1 | h1
    · exact h1
    · exact absurd (Or.inl (Or.inr ⟨_, h1⟩)) hx
    · exact absurd (Or.inr (Or.inr ⟨_, h1⟩)) hx
  have hnode' : B.IsNode (partner x).1 x.1 := ⟨Sym2.eq_swap (a := x.1) (b := (partner x).1) ▸ hnode.1, hnode.2.symm⟩
  have key : ∀ y : General.nodalPts X, (∀ᶠ q in 𝓝 y.1, |f (B.u q) - 0| ≤ 1 / 4) → ∃ κ, 0 < κ ∧ ∀ z, ‖z‖ < κ → |f (B.u (𝒟.pt y z)) - 0| ≤ 1 / 4 := fun y hy => by
    have h1 : ContinuousAt (𝒟.pt y) 0 := (𝒟.chart y).continuousAt_symm (S.w.target y (by simp))
    have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), |f (B.u (𝒟.pt y z)) - 0| ≤ 1 / 4 := h1.eventually (by rw [WideDisks.pt_zero]; exact hy)
    obtain ⟨κ, hκ, h3⟩ := Metric.nhds_basis_ball.mem_iff.1 h2
    exact ⟨κ, hκ, fun z hz => h3 (mem_ball_zero_iff.2 hz)⟩
  obtain ⟨κ₁, hκ₁, h1⟩ := key x (test_near S.pub hf hf0 hx rfl)
  obtain ⟨κ₂, hκ₂, h2⟩ := key (partner x) (test_near S.pub hf hf0 (S.pub.notMem_punct hnode') (S.pub.nodal _ _ hnode).2.symm)
  have hκ : 0 < min 1 (min κ₁ κ₂) := lt_min one_pos (lt_min hκ₁ hκ₂)
  refine ⟨_, hκ, min_le_left _ _, ?_⟩
  filter_upwards [S.u_nbhd x hκ ((min_le_left _ _).trans (by norm_num)) hf (v := 0) (ε := 1 / 4) (by norm_num) (fun z _ hz => h1 z (hz.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    fun _ z _ hz => h2 z (hz.trans_le ((min_le_right _ _).trans (min_le_right _ _)))] with n a1 t ht htp
  exact hU' _ (a1 t ht htp)

/-- **CHC1 on the necks**: `u_n(t_n) → u(x)` if `t_n` is near `x` and `x` is not a puncture. -/
theorem u_near (D : P.Deg 𝒟 F 𝒰) {t : ∀ n, (Z n).S} {x : X.S} (hx : x ∉ B.punct) (h : Near D.inp.degeneration t x) : Tendsto (fun n => (Bn n).u (t n)) 𝒰 (𝓝 (B.u x)) := by
  have htp : ∀ᶠ n in 𝒰, t n ∉ (Bn n).punct := by
    rcases 𝒰.em fun n => t n ∈ (Bn n).punct with h1 | h1
    · exact absurd (S.mem_punct_of_near D h h1) hx
    · exact h1
  refine tendsto_nhds.2 fun U hU hxU => ?_
  rcases D.near_iff.1 h with ⟨hxn, q', hq', ht⟩ | ⟨hxn, ht⟩
  · obtain ⟨f, hf, hf0, hU'⟩ := exists_test (isClosed_singleton (x := B.u x)) hU (singleton_subset_iff.2 hxU)
    have h1 : ∀ᶠ n in 𝒰, q' n ∉ General.nodalPts X := hq'.eventually ((General.finite_nodalPts X).isClosed.isOpen_compl.mem_nhds hxn)
    have h2 : ∀ᶠ n in 𝒰, q' n ∉ B.punct := hq'.eventually (S.pub.finite_punct.isClosed.isOpen_compl.mem_nhds hx)
    filter_upwards [ht, h1, h2, hq'.eventually (test_near S.pub hf (hf0 _ rfl) hx rfl), S.le (P.u_lim f hf (1 / 4) (by norm_num))] with n a1 a2 a3 a4 a5
    have a6 := a5 (q' n) a2 a3
    refine hU' _ ?_
    show |f ((Bn n).u (t n)) - 0| ≤ 3 * (1 / 4)
    rw [a1]
    rw [abs_le] at *; constructor <;> linarith [a4.1, a4.2, a6.1, a6.2]
  · obtain ⟨κ, hκ, -, h1⟩ := S.exists_node_mem (x := ⟨x, hxn⟩) hx hU hxU
    filter_upwards [ht κ hκ, htp, h1] with n a1 a2 a3 using a3 _ a1 a2

/-- **The neighbourhoods of a neck at a puncture are mapped near the periodic orbit.** -/
theorem exists_nbhd_mem (hm : 2 ≤ m) (δ : WeightSequence J) {x : General.nodalPts X} (hx : x.1 ∈ B.punct) {R : orbits H} (hR : B.orbit x.1 = some R) {γ : EmbeddedLoop E Q} (hγ : γ ∈ R.1.reps) {U : Set Q} (hU : IsOpen U) (hγU : range γ.1 ⊆ U) :
    ∃ κ, 0 < κ ∧ κ ≤ 1 ∧ ∀ᶠ n in 𝒰, ∀ t ∈ P.nb 𝒟 n x κ, t ∉ (Bn n).punct → (Bn n).u t ∈ U := by
  obtain ⟨f, hf, hf0, hU'⟩ := exists_test (isCompact_range γ.2.continuous).isClosed hU hγU
  have hV : IsOpen {y | |f y - 0| < 1 / 4} := isOpen_lt (hf.sub continuous_const).abs continuous_const
  have hγV : range γ.1 ⊆ {y | |f y - 0| < 1 / 4} := fun y hy => by
    rw [mem_setOf_eq, hf0 y hy]; norm_num
  have hx' : (partner x).1 ∈ B.punct ∧ B.orbit (partner x).1 = some R := by
    rcases S.iface_of_mem_punct hx with h | h
    · exact ⟨Or.inr (Or.inr ⟨_, h⟩), (S.pub.orbit_iface _ _ h).symm.trans hR⟩
    · exact ⟨Or.inl (Or.inr ⟨_, h⟩), (S.pub.orbit_iface _ _ h).trans hR⟩
  have hch : ∀ y : General.nodalPts X, (NodedSurface.ofNodal X).IsHolChart (𝒟.chart y) y.1 := fun y => P1soHolChart.isHolChart ⟨(𝒟.hol y).smooth, (𝒟.hol y).smooth_symm, (𝒟.hol y).holo⟩ (𝒟.mem y) (𝒟.zero y)
  obtain ⟨κ₁, hκ₁, h1⟩ := S.pub.exists_disc_mem hm δ hx (hch x) hR hγ hV hγV
  obtain ⟨κ₂, hκ₂, h2⟩ := S.pub.exists_disc_mem hm δ hx'.1 (hch (partner x)) hx'.2 hγ hV hγV
  have hκ : 0 < min 1 (min κ₁ κ₂) := lt_min one_pos (lt_min hκ₁ hκ₂)
  refine ⟨_, hκ, min_le_left _ _, ?_⟩
  filter_upwards [S.u_nbhd x hκ ((min_le_left _ _).trans (by norm_num)) hf (v := 0) (ε := 1 / 4) (by norm_num) (fun z hz0 hz => (h1 z hz0 (hz.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le)
      fun _ z hz0 hz => (h2 z hz0 (hz.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).le] with n a1 t ht htp
  exact hU' _ (a1 t ht htp)

/-- **The points near a free puncture are mapped near the periodic orbit.** -/
theorem exists_free_mem (hm : 2 ≤ m) (δ : WeightSequence J) {x : X.S} (hx : x ∈ B.punct) {ψ : OpenPartialHomeomorph X.S ℂ} (hψ : (NodedSurface.ofNodal X).IsHolChart ψ x)
    (hψn : ∀ z, 0 < ‖z‖ → ‖z‖ ≤ 1 → ψ.symm z ∉ General.nodalPts X ∧ ψ.symm z ∉ B.punct) {R : orbits H} (hR : B.orbit x = some R) {γ : EmbeddedLoop E Q} (hγ : γ ∈ R.1.reps) {U : Set Q} (hU : IsOpen U) (hγU : range γ.1 ⊆ U) :
    ∃ κ, 0 < κ ∧ κ ≤ 1 ∧ ∀ᶠ n in 𝒰, ∀ z, 0 < ‖z‖ → ‖z‖ < κ → (Bn n).u (P.φ n (ψ.symm z)) ∈ U := by
  obtain ⟨f, hf, hf0, hU'⟩ := exists_test (isCompact_range γ.2.continuous).isClosed hU hγU
  have hV : IsOpen {y | |f y - 0| < 1 / 4} := isOpen_lt (hf.sub continuous_const).abs continuous_const
  have hγV : range γ.1 ⊆ {y | |f y - 0| < 1 / 4} := fun y hy => by
    rw [mem_setOf_eq, hf0 y hy]; norm_num
  obtain ⟨κ, hκ, h1⟩ := S.pub.exists_disc_mem hm δ hx hψ hR hγ hV hγV
  refine ⟨min 1 κ, lt_min one_pos hκ, min_le_left _ _, ?_⟩
  filter_upwards [S.le (P.u_lim f hf (1 / 4) (by norm_num))] with n a1 z hz0 hz
  obtain ⟨a2, a3⟩ := hψn z hz0 (hz.le.trans (min_le_left _ _))
  have a4 := a1 _ a2 a3
  have a5 : |f (B.u (ψ.symm z)) - 0| < 1 / 4 := h1 z hz0 (hz.trans_le (min_le_right _ _))
  refine hU' _ ?_
  rw [abs_lt] at a5
  rw [abs_le] at *; constructor <;> linarith [a4.1, a4.2, a5.1, a5.2]

end Compact

end Setup

end PubLim

end SFT
