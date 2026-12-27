import SFT.Building.ConvergesDomains

/-!
# Points, floors and angles of convergent buildings in a family of domains

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 10 and Theorem 3.4; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field
theory*, 4.5, 7.3 and 10.2; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.2.

Let the buildings `B_n` converge to `B` in the sense of `GeometricLim`, and let the domains be written as members of a uniformizing family of the domain of `B` (`DomRep`). Then a point `q` of the domain of
`B` gives points of the domains of the `B_n` (`DomRep.pt`).

* `DomRep.near`: if `p_n → q`, then the points of `p_n` converge to `q` or escape into the neck at `q`.
* **`DomRep.iface`**: an interface of `B` is glued in `B_n` if and only if it lies in the inside of a floor of `B_n`.
* **`DomRep.floor`**: the floors of the points, for all points at the same time.
* **`DomRep.tendsto_a`**, `DomRep.tendsto_u`: convergence of the maps, uniformly near every point which is neither a node nor a puncture.
* **`DomRep.exists_dirs`**: the directions of the gluing parameters at the interfaces, and the angles of the `B_n`.
* **`exists_domRep`**: such a representation exists.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem BuildingData

/-! ## 1. Convergence along an ultrafilter and convergence near a point -/

/-- **Uniformity near a point.** Let `𝒰` be an ultrafilter on `ℕ` which contains all tails. If `f_n(p_n) → z` for all `p_n → q`, then `f_n(y) → z` for `n → 𝒰` and `y → q` together. -/
theorem tendsto_prod_of_seq {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {f : ℕ → S → T} {q : S} [(𝓝 q).IsCountablyGenerated] {z : T}
    (h : ∀ p : ℕ → S, Tendsto p 𝒰 (𝓝 q) → Tendsto (fun n => f n (p n)) 𝒰 (𝓝 z)) : Tendsto (fun x : ℕ × S => f x.1 x.2) (𝒰 ×ˢ 𝓝 q) (𝓝 z) := by
  classical
  intro V hV
  by_contra hcon
  obtain ⟨N, hN⟩ := (𝓝 q).exists_antitone_basis
  -- for every `k` the set of the `n` with a point of `N_k` which is not mapped to `V` belongs to `𝒰`
  have h1 : ∀ k, ∀ᶠ n in 𝒰, ∃ y ∈ N k, f n y ∉ V := fun k => by
    by_contra h2
    have h3 := Ultrafilter.eventually_not.2 h2
    refine hcon (mem_map.2 (Filter.mem_of_superset (prod_mem_prod h3 (hN.1.mem_of_mem (i := k) trivial)) fun x hx => ?_))
    by_contra h4
    exact hx.1 ⟨x.2, hx.2, h4⟩
  let K : ℕ → ℕ := fun n => Nat.findGreatest (fun k => ∃ y ∈ N k, f n y ∉ V) n
  have h2 : ∀ k, ∀ᶠ n in 𝒰, k ≤ K n ∧ ∃ y ∈ N (K n), f n y ∉ V := fun k => by
    filter_upwards [h1 k, h𝒰 (eventually_ge_atTop k)] with n a b
    exact ⟨Nat.le_findGreatest b a, Nat.findGreatest_spec (P := fun k => ∃ y ∈ N k, f n y ∉ V) b a⟩
  let p : ℕ → S := fun n => if hn : ∃ y ∈ N (K n), f n y ∉ V then hn.choose else q
  have hp : ∀ k, ∀ᶠ n in 𝒰, p n ∈ N k ∧ f n (p n) ∉ V := fun k => by
    filter_upwards [h2 k] with n ⟨a, b⟩
    have e : p n = b.choose := dif_pos b
    rw [e]
    exact ⟨hN.2 a b.choose_spec.1, b.choose_spec.2⟩
  have h3 := h p (hN.1.tendsto_right_iff.2 fun k _ => (hp k).mono fun n h => h.1)
  obtain ⟨n, a, b⟩ := ((hp 0).and (h3 hV)).exists
  exact a.2 b

/-- **Subsequences.** A statement `E` holds for the ultrafilter if it holds for the tails of all sequences `ν` along which countably many given statements hold, which hold for the ultrafilter. -/
theorem eventually_of_subseq {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {A : ℕ → ℕ → Prop} {F : ℕ → Prop} (hA : ∀ j, ∀ᶠ n in 𝒰, A j n)
    (h : ∀ ν : ℕ → ℕ, StrictMono ν → (∀ j, ∀ᶠ m in atTop, A j (ν m)) → ∃ᶠ m in atTop, F (ν m)) : ∀ᶠ n in 𝒰, F n := by
  by_contra hcon
  have h1 := Ultrafilter.eventually_not.2 hcon
  have h2 : ∀ m, ∀ᶠ n in 𝒰, ¬ F n ∧ ∀ j ≤ m, A j n := fun m => h1.and ((eventually_all_finite (finite_Iic m)).2 fun j _ => hA j)
  obtain ⟨ν, hν, h3⟩ := extraction_forall_of_frequently fun m => (h2 m).frequently.filter_mono h𝒰
  obtain ⟨m, hm⟩ := (h ν hν fun j => (eventually_ge_atTop j).mono fun m hm => (h3 m).2 j hm).exists
  exact (h3 m).1 hm

/-- The neighbourhoods of a point of a surface have a countable basis. -/
theorem countable_nhds (X : NodalSurface 0) (q : X.S) : (𝓝 q).IsCountablyGenerated := by
  have h := (chartAt E2 q).symm_map_nhds_eq (mem_chart_source E2 q)
  rw [← h]
  infer_instance

/-- The inclusion of a piece is continuous. -/
theorem continuous_piece {I : Type} [Finite I] {X : I → NodalSurface 0} (c : I) : Continuous (inc X c) := continuous_sigmaMk (σ := fun c => (X c).S)

/-! ## 2. The representation -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {ι : Type} {𝒰 : Ultrafilter ι} {I : Type} [Fintype I] {X : I → NodalSurface 0} {𝒟 : ∀ c, SmallDiskStructure (X c)}
  {Z : ι → I → NodalSurface 0} {k : ℕ} {δ₀ : OrbitsStar H → ℝ} {B : BuildingData H (NodedSurface.sigma X)}
  {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))} {P F₀ : Set (NodedSurface.sigma X).S}

/-- **The domains of the `B_n` as members of the family `𝓕`**, with parameters which tend to the centre. -/
structure DomRep (Λ : GeometricLim Φ B Bn) (𝓕 : BuildingFamily B P F₀) where
  cc : ι → MultiPar X
  v : ι → 𝓕.DefPar
  ψ : ∀ n c, (𝓕.𝔅.𝒟 c).Glued (cc n c) → (Z n c).S
  v_lim : Tendsto v 𝒰 (𝓝 0)
  rep : ∀ c, GluedRep (Φ c) (𝓕.𝔅.𝒟 c) (fun n => cc n c) (fun n => (𝓕.S.G c).𝔡.j (v n c)) fun n => ψ n c
  free : ∀ c z, inc X c z ∈ B.free → ∀ᶠ n in 𝒰, ψ n c ((𝓕.𝔅.𝒟 c).proj (cc n c) z) = Λ.tr n c z

/-- **The representation exists.** -/
theorem exists_domRep (Λ : GeometricLim Φ B Bn) (𝓕 : BuildingFamily B P F₀) (ha : ∀ c, ∃ a : ℤ, ∀ᶠ n in 𝒰, (Z n c).arithGenus = a)
    (hPd : ∀ c x, Disjoint (markedPieces B P c).marks ((𝒟 c).cdisk x 1))
    (hP : ∀ c, (markedPieces B P c).Admissible ∧ (markedPieces B P c).marks.Nonempty ∧ ∀ x, ¬ IsUnstableWith (X c) (markedPieces B P c).marks x) : Nonempty (DomRep Λ 𝓕) := by
  choose a ha using ha
  choose cc v ψ h1 h2 h3 using fun c => exists_gluedRep Λ 𝓕 (ha c) (hPd c) (hP c).1 (hP c).2.1 (hP c).2.2
  exact ⟨⟨fun n c => cc c n, fun n c => v c n, fun n c => ψ c n, tendsto_pi_nhds.2 h1, h2, h3⟩⟩

namespace DomRep

variable {Λ : GeometricLim Φ B Bn} {𝓕 : BuildingFamily B P F₀} (R : DomRep Λ 𝓕)

/-- The point of the domain of `B_n` which belongs to `q`. -/
def pt (n : ι) (c : I) (q : (X c).S) : (Z n c).S := R.ψ n c ((𝓕.𝔅.𝒟 c).proj (R.cc n c) q)

theorem near_of_notMem {c : I} {p : ι → (X c).S} {q : (X c).S} (hq : q ∉ General.nodalPts (X c)) (hp : Tendsto p 𝒰 (𝓝 q)) : Near (Φ c) (fun n => R.pt n c (p n)) q := Or.inl ((R.rep c).lim p q hq hp)

theorem near {c : I} {p : ι → (X c).S} {q : (X c).S} (hp : Tendsto p 𝒰 (𝓝 q)) (hd : ∀ᶠ n in 𝒰, p n ∈ (𝓕.𝔅.𝒟 c).dom (R.cc n c))
    (hn : ∀ y : General.nodalPts (X c), q = y.1 → Tendsto (fun n => (R.cc n c).at' y / (𝓕.𝔅.𝒟 c).chart y (p n)) 𝒰 (𝓝 0)) : Near (Φ c) (fun n => R.pt n c (p n)) q :=
  (R.rep c).near hp hd hn

/-- The parameter of a neck tends to `0`. -/
theorem at_lim (c : I) (x : General.nodalPts (X c)) : Tendsto (fun n => (R.cc n c).at' x) 𝒰 (𝓝 0) := by
  have h1 := (R.rep c).c_lim
  have h2 : Continuous fun a : PlumbingPar (X c) => a.at' x := (continuous_apply (nodeOf x)).comp continuous_subtype_val
  exact (h2.tendsto _).comp h1

include R in
/-- The two sides of a glued neck belong to the same floor of `B_n`. -/
theorem floor_eq_of_ne {c : I} {x : General.nodalPts (X c)} (h : ∀ᶠ n in 𝒰, (R.cc n c).at' x ≠ 0) : Λ.g (B.floor (inc X c x.1)) = Λ.g (B.floor (inc X c (partner x).1)) := by
  have hc : ∀ᶠ n in 𝒰, (Φ c).c x n ≠ 0 := by
    filter_upwards [h, (R.rep c).at_zero x] with n a b using fun h => a (b.1.1 h)
  -- a point in the middle of the neck
  let w : ι → ℂ := fun n => ((√‖(Φ c).c x n‖ : ℝ) : ℂ)
  have hs : Tendsto (fun n => √‖(Φ c).c x n‖) 𝒰 (𝓝 0) := by
    have := ((Φ c).c_lim x).norm.sqrt
    rwa [norm_zero, Real.sqrt_zero] at this
  have hwn : ∀ n, ‖w n‖ = √‖(Φ c).c x n‖ := fun n => by rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hw : Tendsto w 𝒰 (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 (hs.congr fun n => (hwn n).symm)
  have ht : ∀ᶠ n in 𝒰, w n ∈ ((Φ c).W x n).target := by
    filter_upwards [(Φ c).W_target x, hc, hs.eventually (gt_mem_nhds one_pos)] with n a b d
    refine (a _).2 ⟨by rwa [hwn], Or.inr ?_⟩
    have h1 : 0 < √‖(Φ c).c x n‖ := Real.sqrt_pos.2 (norm_pos_iff.2 b)
    have h2 := Real.mul_self_sqrt (norm_nonneg ((Φ c).c x n))
    rw [hwn]; nlinarith
  have h1 : (Φ c).Esc x fun n => ((Φ c).W x n).symm (w n) := by
    refine ⟨ht.mono fun n a => ((Φ c).W x n).map_target a, hw.congr' (ht.mono fun n a => (((Φ c).W x n).right_inv a).symm), ?_⟩
    refine tendsto_zero_iff_norm_tendsto_zero.2 (hs.congr' ?_)
    filter_upwards [ht, hc] with n a b
    rw [((Φ c).W x n).right_inv a, norm_div, hwn, Real.div_sqrt]
  have h2 := (Φ c).esc_partner h1 hc
  obtain ⟨n, a, b⟩ := ((Λ.floor_near c _ x.1 (Or.inr ⟨x.2, h1⟩)).and (Λ.floor_near c _ (partner x).1 (Or.inr ⟨(partner x).2, h2⟩))).exists
  exact a.symm.trans b

/-- **An interface is glued in `B_n` if and only if it lies in the inside of a floor.** -/
theorem iface {c : I} {x : General.nodalPts (X c)} (h : B.IsIface (inc X c x.1) (inc X c (partner x).1)) :
    ∀ᶠ n in 𝒰, ((R.cc n c).at' x ≠ 0 ↔ Λ.g (B.floor (inc X c x.1) + 1) = Λ.g (B.floor (inc X c x.1))) := by
  by_cases hg : Λ.g (B.floor (inc X c x.1) + 1) = Λ.g (B.floor (inc X c x.1))
  · filter_upwards [Λ.glue c x h hg, (R.rep c).at_zero x] with n a b using iff_of_true (fun h => a (b.1.2 h)) hg
  · have h1 : ¬ ∀ᶠ n in 𝒰, (R.cc n c).at' x ≠ 0 := fun h1 => hg (by rw [← h.2]; exact (R.floor_eq_of_ne h1).symm)
    exact (Ultrafilter.eventually_not.2 h1).mono fun n a => iff_of_false a hg

/-- **Points of the domains of the `B_n`** which are given by `p_n → q` converge to `q`, or they lie in a neck and converge to a point of the disc at the other side. -/
theorem near_or {c : I} {p : ι → (X c).S} {q : (X c).S} (hp : Tendsto p 𝒰 (𝓝 q)) (hd : ∀ᶠ n in 𝒰, p n ∈ (𝓕.𝔅.𝒟 c).dom (R.cc n c)) :
    Near (Φ c) (fun n => R.pt n c (p n)) q ∨ ∃ (y : General.nodalPts (X c)) (w : ℂ), q = y.1 ∧ w ≠ 0 ∧ ‖w‖ ≤ 1 ∧ (∀ᶠ n in 𝒰, (R.cc n c).at' y ≠ 0) ∧
      Near (Φ c) (fun n => R.pt n c (p n)) ((𝓕.𝔅.𝒟 c).pt (partner y) w) := by
  by_cases hq : q ∈ General.nodalPts (X c)
  swap
  · exact Or.inl (R.near_of_notMem hq hp)
  set 𝒟₁ := 𝓕.𝔅.𝒟 c
  let y : General.nodalPts (X c) := ⟨q, hq⟩
  have h1 : Tendsto (fun n => 𝒟₁.chart y (p n)) 𝒰 (𝓝 0) := by
    have := ((𝒟₁.chart y).continuousAt (𝒟₁.mem y)).tendsto.comp hp
    rwa [𝒟₁.zero] at this
  have h2 : ∀ᶠ n in 𝒰, p n ∈ 𝒟₁.disk y 1 := hp.eventually ((𝒟₁.isOpen_disk y 1).mem_nhds (𝒟₁.self_mem_disk y one_pos))
  have h3 : ∀ᶠ n in 𝒰, (R.cc n c).at' y ≠ 0 → ‖(R.cc n c).at' y‖ < ‖𝒟₁.chart y (p n)‖ := by
    filter_upwards [h2, hd] with n a b using (mem_dom_iff (disk_subset_cdisk y 1 a)).1 b
  obtain ⟨w, hw, h4⟩ := exists_tendsto_of_mem_compact (𝒰 := 𝒰) (isCompact_closedBall (0 : ℂ) 1) (t := fun n => (R.cc n c).at' y / 𝒟₁.chart y (p n)) (by
    filter_upwards [h3] with n a
    rw [mem_closedBall_zero_iff, norm_div]
    by_cases h0 : (R.cc n c).at' y = 0
    · rw [h0, norm_zero, zero_div]; exact zero_le_one
    · exact div_le_one_of_le₀ (a h0).le (norm_nonneg _))
  rw [mem_closedBall_zero_iff] at hw
  by_cases hw0 : w = 0
  · subst hw0
    exact Or.inl (R.near hp hd fun y' hy' => by obtain rfl : y = y' := Subtype.ext hy'; exact h4)
  have h5 : ∀ᶠ n in 𝒰, (R.cc n c).at' y ≠ 0 := (h4.eventually_ne hw0).mono fun n a h => a (by rw [h, zero_div])
  refine Or.inr ⟨y, w, rfl, hw0, hw, h5, ?_⟩
  have h6 := R.near_of_notMem (pt_notMem (𝒟 := 𝒟₁) (x := partner y) hw0 hw) (tendsto_pt h4 hw)
  have e : ∀ᶠ n in 𝒰, R.pt n c (𝒟₁.pt (partner y) ((R.cc n c).at' y / 𝒟₁.chart y (p n))) = R.pt n c (p n) := by
    filter_upwards [h2, h3, h5] with n a b d
    have b := b d
    have hz : 0 < ‖𝒟₁.chart y (p n)‖ := (norm_nonneg _).trans_lt b
    have hz1 : ‖(R.cc n c).at' y / 𝒟₁.chart y (p n)‖ < 1 := by rw [norm_div]; exact (div_lt_one hz).2 b
    have h7 : 𝒟₁.RelAt (R.cc n c) y (p n) (𝒟₁.pt (partner y) ((R.cc n c).at' y / 𝒟₁.chart y (p n))) :=
      ⟨d, a, 𝒟₁.pt_mem_disk hz1.le hz1, by rw [chart_pt hz1.le, mul_div_cancel₀ _ (norm_pos_iff.1 hz)]⟩
    exact congrArg (R.ψ n c) h7.proj_eq.symm
  exact h6.elim (fun h => Or.inl ((Φ c).lim_congr h e)) fun ⟨h, h'⟩ => Or.inr ⟨h, (Φ c).esc_congr h' e⟩

omit [T2Space Q] in
theorem floor_const_disc (hB : B.IsShape) (𝒟₁ : ∀ c, SmallDiskStructure (X c)) {c : I} {y : General.nodalPts (X c)} {w : ℂ} (hw : ‖w‖ ≤ 1) :
    B.floor (inc X c ((𝒟₁ c).pt y w)) = B.floor (inc X c y.1) := by
  have h1 : IsPreconnected (inc X c '' (𝒟₁ c).cdisk y 1) := (SmallDiskStructure.isPreconnected_cdisk y).image _ (continuous_piece c).continuousOn
  exact hB.floor_const.apply_eq_of_isPreconnected h1 (mem_image_of_mem _ (pt_mem_cdisk hw hw)) (mem_image_of_mem _ (self_mem_cdisk y zero_le_one))

/-- **The floors of the points of the domains of the `B_n`.** -/
theorem floor (hB : B.IsShape) (c : I) : ∀ᶠ n in 𝒰, ∀ q ∈ (𝓕.𝔅.𝒟 c).dom (R.cc n c), (Bn n).floor (inc (Z n) c (R.pt n c q)) = Λ.g (B.floor (inc X c q)) := by
  refine eventually_forall_of_section (T := fun _ => (X c).S) (A := fun n => (𝓕.𝔅.𝒟 c).dom (R.cc n c)) fun p hp => ?_
  obtain ⟨q, -, hq⟩ := exists_tendsto_of_mem_compact (𝒰 := 𝒰) (isCompact_univ (X := (X c).S)) (t := p) (Eventually.of_forall fun _ => mem_univ _)
  have h1 : ∀ᶠ n in 𝒰, B.floor (inc X c (p n)) = B.floor (inc X c q) :=
    ((continuous_piece c).continuousAt.tendsto.comp hq).eventually (hB.floor_const.eventually_eq (inc X c q))
  rcases R.near_or hq hp with h2 | ⟨y, w, rfl, -, hw, h3, h2⟩
  · filter_upwards [h1, Λ.floor_near c _ q h2] with n a b
    rw [a]; exact b
  · filter_upwards [h1, Λ.floor_near c _ _ h2] with n a b
    rw [a, R.floor_eq_of_ne h3, ← floor_const_disc hB 𝓕.𝔅.𝒟 (y := partner y) hw]; exact b

/-! ## 3. The maps away from the nodes and the punctures -/

theorem tendsto_a_seq {c : I} {q : (X c).S} (hq : q ∉ General.nodalPts (X c)) (hq' : inc X c q ∉ B.punct) {p : ι → (X c).S} (hp : Tendsto p 𝒰 (𝓝 q)) :
    Tendsto (fun n => (Bn n).a (inc (Z n) c (R.pt n c (p n))) - Λ.s (B.floor (inc X c q)) n) 𝒰 (𝓝 (B.a (inc X c q))) := Λ.a_near c _ q hq' (R.near_of_notMem hq hp)

theorem tendsto_u_seq {c : I} {q : (X c).S} (hq : q ∉ General.nodalPts (X c)) (hq' : inc X c q ∉ B.punct) {p : ι → (X c).S} (hp : Tendsto p 𝒰 (𝓝 q)) :
    Tendsto (fun n => (Bn n).u (inc (Z n) c (R.pt n c (p n)))) 𝒰 (𝓝 (B.u (inc X c q))) := Λ.u_near c _ q hq' (R.near_of_notMem hq hp)

/-! ## 4. Directions and angles -/

/-- **The directions of the gluing parameters at an interface**, or the angles of the `B_n`, converge to the angle of `B`, in the coordinates of the discs of the family. -/
theorem exists_dirs (A : AngleLim Φ B Bn) {c : I} {x : General.nodalPts (X c)} (h : B.IsIface (inc X c x.1) (inc X c (partner x).1)) :
    ∃ (d : ι → ℂ) (d₀ : ℂ), ‖d₀‖ = 1 ∧ (∀ᶠ n in 𝒰, ‖d n‖ = 1) ∧ Tendsto d 𝒰 (𝓝 d₀) ∧ (∀ᶠ n in 𝒰, (R.cc n c).at' x = ‖(R.cc n c).at' x‖ * d n) ∧
      (∀ w, w ∈ B.angle (inc X c x.1) (inc X c (partner x).1) ↔ ∃ r : ℝ, 0 < r ∧ dProd ((𝓕.𝔅.𝒟 c).chart x) ((𝓕.𝔅.𝒟 c).chart (partner x)) x.1 (partner x).1 w = r * d₀) ∧
      ∀ᶠ n in 𝒰, (R.cc n c).at' x = 0 → ∀ v : E2 × E2,
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (R.ψ n c) ((𝓕.𝔅.𝒟 c).proj (R.cc n c) x.1) (((𝓕.𝔅.𝒟 c).plumb (R.cc n c)).dproj x.1 v.1),
          mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (R.ψ n c) ((𝓕.𝔅.𝒟 c).proj (R.cc n c) (partner x).1) (((𝓕.𝔅.𝒟 c).plumb (R.cc n c)).dproj (partner x).1 v.2)) ∈
            (Bn n).angle (inc (Z n) c (R.pt n c x.1)) (inc (Z n) c (R.pt n c (partner x).1)) ↔
          ∃ r : ℝ, 0 < r ∧ dProd ((𝓕.𝔅.𝒟 c).chart x) ((𝓕.𝔅.𝒟 c).chart (partner x)) x.1 (partner x).1 v = r * d n := by
  refine (R.rep c).exists_dir x (A.norm c x) (A.tendsto c x h) (A.c_eq c x h) (A.angle c x h)
    (An := fun n => (Bn n).angle (inc (Z n) c (R.pt n c x.1)) (inc (Z n) c (R.pt n c (partner x).1))) ?_
  filter_upwards [A.angle_n c x h, (R.rep c).at_zero x, (R.rep c).at_zero (partner x)] with n a b b' h0 w
  have h1 := b.1.1 h0
  have e1 : R.pt n c x.1 = ((Φ c).W x n).symm 0 := b.2 h1
  have e2 : R.pt n c (partner x).1 = ((Φ c).W (partner x) n).symm 0 := b'.2 (by rw [(R.cc n c).at_partner]; exact h1)
  rw [e1, e2]
  exact a h0 w

end DomRep

/-- **The maps converge uniformly near the points which are neither nodes nor punctures**, for sequences. -/
theorem DomRep.tendsto_a {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {Z : ℕ → I → NodalSurface 0} {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c}
    {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))} {Λ : GeometricLim Φ B Bn} {𝓕 : BuildingFamily B P F₀} (R : DomRep Λ 𝓕) {c : I} {q : (X c).S} (hq : q ∉ General.nodalPts (X c))
    (hq' : inc X c q ∉ B.punct) :
    Tendsto (fun x : ℕ × (X c).S => (Bn x.1).a (inc (Z x.1) c (R.pt x.1 c x.2)) - Λ.s (B.floor (inc X c q)) x.1) (𝒰 ×ˢ 𝓝 q) (𝓝 (B.a (inc X c q))) :=
  have := countable_nhds (X c) q
  tendsto_prod_of_seq h𝒰 (f := fun n y => (Bn n).a (inc (Z n) c (R.pt n c y)) - Λ.s (B.floor (inc X c q)) n) fun _ hp => R.tendsto_a_seq hq hq' hp

theorem DomRep.tendsto_u {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {Z : ℕ → I → NodalSurface 0} {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c}
    {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))} {Λ : GeometricLim Φ B Bn} {𝓕 : BuildingFamily B P F₀} (R : DomRep Λ 𝓕) {c : I} {q : (X c).S} (hq : q ∉ General.nodalPts (X c))
    (hq' : inc X c q ∉ B.punct) :
    Tendsto (fun x : ℕ × (X c).S => (Bn x.1).u (inc (Z x.1) c (R.pt x.1 c x.2))) (𝒰 ×ˢ 𝓝 q) (𝓝 (B.u (inc X c q))) :=
  have := countable_nhds (X c) q
  tendsto_prod_of_seq h𝒰 (f := fun n y => (Bn n).u (inc (Z n) c (R.pt n c y))) fun _ hp => R.tendsto_u_seq hq hq' hp

end SFT
