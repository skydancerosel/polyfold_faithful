import SFT.Filler.SectionLinks
import SFT.Filler.SectionNeck

/-!
# Sections along a building in the charts at the pairs

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 8.3 and 11.3; *Polyfold and SFT Notes II* (arXiv 1808.04939), Proposition 3.9 and Theorem 3.20.

At a pair `j` (an interface pair or a nodal pair) with the chart `κ_j`, a section `h` along the building `ũ₀ = (a, u)`, with the parameters `n`, is read as the map
`y ↦ (a(y) + h_ℝ(y), κ_j(u(y)) + Dκ_j h_Q(y))` near the two points of the pair, a map into `ℝ × ℝᵈ`. It is affine in `h`. At an interface pair it is asymptotic to the orbit in the chart.

* `exists_ifCut`: the part of a pair of half cylinders which comes from the cut-off of the standard maps.
* `kOrb`: the weighted orbit at an interface pair in the chart. `elSc j`: the pairs `(P, h)` or `(b, h)`; `hlf j b x`: the maps on the two half cylinders.
* `kn j y`: the affine map `(x, v) ↦ (a(y) + x, κ_j(u(y)) + Dκ_j v)`, and `kL j y`, the inverse of its linear part.
* **`fld_sub`**, `fld_node`: the change of the field `E_n` in the discs at the pairs.
* **`exists_ifRead`**, **`exists_ndRead`**: the reading at a pair is sc-smooth, and for `s ≥ s₁` it is `kn j y` of the section.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (fstSc sndSc expProfile glLength glTwist IsCutoff HalfP HalfN)
open SFT.Fredholm (Ambient tanMap)

local notation "β₀" => Real.smoothTransition
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}
  {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ} {v₀ : (ZSp δ hB N) 0}

/-! ## 1. The cut-off of the standard maps -/

/-- **`(β(s) - 1)` times the standard maps** on the two half cylinders, as an sc-smooth family of pairs with compact support. -/
theorem exists_ifCut [Fintype (FreePunct B)] {d : ℕ} (o : WOrbitRN d) {γ₀ : S¹ → RN d} (hγ₀ : γ₀ ∈ o.cls) (z : IfacePair B) :
    ∃ G : NPar B → (WeightedOrbit.sc o) 0, IsScSmooth (E := ScBanach.const (NPar B)) (F := WeightedOrbit.sc o) univ G ∧ ∀ m, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
      valP (G m) (upP p) = (β₀ p.1 - 1) • stdEnd (loopR γ₀) o.T o.k (m.1 z).1 (m.1 z).2.2.1 p ∧
      valN (G m) (dnP p) = (β₀ p.1 - 1) • stdEnd (loopR γ₀) (-o.T) (-(o.k : ℤ)) (m.1 z).2.1 ((m.1 z).2.2.1 + o.k * (m.1 z).2.2.2) p := by
  have hg : ContDiff ℝ ∞ (loopR γ₀) := (o.isLoopEmbedding hγ₀).smooth.contDiff
  have hβ : ContDiff ℝ ∞ β₀ := Real.smoothTransition.contDiff
  have hgp : ∀ t, loopR γ₀ (t + 1) = loopR γ₀ t := loopR_per _
  have std : ∀ (τ : ℝ) (κ : ℤ) {c m : NPar B × ℝ × ℝ → ℝ} {s : NPar B × ℝ × ℝ → ℝ × ℝ}, ContDiff ℝ ∞ c → ContDiff ℝ ∞ m → ContDiff ℝ ∞ s →
      ContDiff ℝ ∞ fun q => stdEnd (loopR γ₀) τ κ (c q) (m q) (s q) := fun τ κ c m s hc hm hs =>
    ((contDiff_const.mul (contDiff_fst.comp hs)).add hc).prodMk (hg.comp ((contDiff_const.mul (contDiff_snd.comp hs)).add hm))
  have hn : ContDiff ℝ ∞ fun q : NPar B × ℝ × ℝ => q.1.1 z := (contDiff_apply _ _ z).comp (contDiff_fst.comp contDiff_fst)
  have per : ∀ (τ : ℝ) (κ : ℤ) (c m s t : ℝ), stdEnd (loopR γ₀) τ κ c m (s, t + 1) = stdEnd (loopR γ₀) τ κ c m (s, t) := fun τ κ c m s t => Prod.ext rfl (by
    simp only [stdEnd]
    rw [show (κ : ℝ) * (t + 1) + m = κ * t + m + ((κ : ℤ) : ℝ) by ring, periodic_int hgp])
  obtain ⟨G, hG, hGv⟩ := exists_orbitFamily (N := d) (δ := o.δ) (h0 := o.δ_pos.le) (hmono := o.δ_mono) (P := NPar B) (O := univ) isOpen_univ
    (f := fun q => (β₀ q.2.1 - 1) • stdEnd (loopR γ₀) o.T o.k (q.1.1 z).1 (q.1.1 z).2.2.1 q.2)
    (g := fun q => (β₀ (-q.2.1) - 1) • stdEnd (loopR γ₀) (-o.T) (-(o.k : ℤ)) (q.1.1 z).2.1 ((q.1.1 z).2.2.1 + o.k * (q.1.1 z).2.2.2) (-q.2.1, -q.2.2))
    (((hβ.comp (contDiff_fst.comp contDiff_snd)).sub contDiff_const).smul (std _ _ (contDiff_fst.comp hn)
      (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp hn))) contDiff_snd)).contDiffOn
    (((hβ.comp (contDiff_fst.comp contDiff_snd).neg).sub contDiff_const).smul (std _ _ (contDiff_fst.comp (contDiff_snd.comp hn))
      ((contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp hn))).add
        (contDiff_const.mul (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp hn)))))
      ((contDiff_fst.comp contDiff_snd).neg.prodMk (contDiff_snd.comp contDiff_snd).neg))).contDiffOn
    (fun p _ s t => by simp only [per])
    (fun p _ s t => by
      have := per (-o.T) (-(o.k : ℤ)) (p.1 z).2.1 ((p.1 z).2.2.1 + o.k * (p.1 z).2.2.2) (-s) (-(t + 1))
      rw [show -(t + 1) + 1 = -t by ring] at this
      simp only [this]) (S := 1)
    (fun p _ s hs t => by simp only [Real.smoothTransition.one_of_one_le hs, sub_self, zero_smul])
    (fun p _ s hs t => by simp only [Real.smoothTransition.one_of_one_le (show 1 ≤ -s by linarith), sub_self, zero_smul])
  refine ⟨G, hG, fun m p hp => ⟨?_, ?_⟩⟩
  · rw [show upP p = (⟨p.1, hp⟩, (p.2 : S¹)) from Prod.ext (clampP_of_nonneg hp) rfl]
    exact (hGv m (mem_univ _)).1 ⟨p.1, hp⟩ p.2
  · rw [show dnP p = (⟨-p.1, neg_nonpos.2 hp⟩, ((-p.2 : ℝ) : S¹)) from Prod.ext (clampN_of_nonneg hp) rfl, (hGv m (mem_univ _)).2 ⟨-p.1, neg_nonpos.2 hp⟩ (-p.2)]
    simp only [neg_neg]

/-! ## 2. The orbits and the elements at the pairs -/

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {P : Finset (NodedSurface.sigma Y).S}
  {κ : (NodedSurface.sigma Y).S → OpenPartialHomeomorph Q F} [inst : Fintype (FreePunct B)] {S : SectionChart E (endSystem δ hB) P (emC L) B.u κ} {D : ParField 𝔅 S v₀}
  (Λ : PairLink D) {d : ℕ} (c : F ≃L[ℝ] RN d)

/-- The orbit at an interface pair in the chart. -/
def kLoop (z : IfacePair B) (θ : S¹) : RN d := c (Λ.ch (.inl z) (L.γ z.1.1 θ))

/-- The weighted orbit at an interface pair in the chart. -/
def kOrb (z : IfacePair B) : WOrbitRN d where
  toEmbeddedOrbit := EmbeddedOrbit.mk' (isLoopEmbedding_chart (hB := hB) (Λ.diffeo (.inl z)) c (iface_punct z).1 fun θ => Λ.source _ (Λ.loop z θ)) (perOf_pos (B := B) z.1.1)
    (one_le_covOf (B := B) z.1.1)
  δ := δ.wt (B.orbit z.1.1)
  δ_pos := δ.wt_pos _
  δ_mono := δ.wt_mono _

lemma kOrb_T (z : IfacePair B) : (kOrb Λ c z).T = perOf B z.1.1 := rfl
lemma kOrb_k (z : IfacePair B) : (kOrb Λ c z).k = covOf B z.1.1 := rfl

lemma mem_kOrb (z : IfacePair B) : kLoop Λ c z ∈ (kOrb Λ c z).cls := ⟨0, shiftLoop_zero _⟩

/-- **The elements at the pairs**: `((c^x, c^y, m, ϑ), h)` at an interface pair, `(b, h)` at a nodal pair. -/
def elSc : Pr B → ScBanach
  | .inl z => (ScBanach.const W4).prod (WeightedOrbit.sc (kOrb Λ c z))
  | .inr _ => nvSc d (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)

/-- **The maps on the two half cylinders.** -/
def hlf : ∀ j : Pr B, Bool → (elSc Λ c j) 0 → ℝ × ℝ → Tgt d
  | .inl z, false, x => ifX (kOrb Λ c z) (kLoop Λ c z) x.1 x.2
  | .inl z, true, x => ifY (kOrb Λ c z) (kLoop Λ c z) x.1 x.2
  | .inr _, false, x => nodeX x.1 x.2
  | .inr _, true, x => nodeY x.1 x.2

/-- The affine map `(x, v) ↦ (a(y) + x, κ_j(u(y)) + Dκ_j v)`. -/
def kn (j : Pr B) (y : (NodedSurface.sigma Y).S) (w : ℝ × (Fin N → ℝ)) : Tgt d := (B.a y + w.1, c (Λ.ext j (emC L (B.u y)) + Λ.Θ j (emC L (B.u y)) w.2))

variable (𝒜 : Ambient J (emC L))

/-- The inverse of the linear part of `kn`. -/
def kL (j : Pr B) (y : (NodedSurface.sigma Y).S) (w : Tgt d) : ℝ × (Fin N → ℝ) := (w.1, 𝒜.pr (emC L (B.u y)) (Λ.Θ' j (emC L (B.u y)) (c.symm w.2)))

lemma kL_smul (j : Pr B) (y : (NodedSurface.sigma Y).S) (r : ℝ) (w : Tgt d) : kL Λ c 𝒜 j y (r • w) = r • kL Λ c 𝒜 j y w := by
  refine Prod.ext rfl ?_
  simp only [kL, Prod.smul_snd, map_smul]

lemma kL_add (j : Pr B) (y : (NodedSurface.sigma Y).S) (w w' : Tgt d) : kL Λ c 𝒜 j y (w + w') = kL Λ c 𝒜 j y w + kL Λ c 𝒜 j y w' := by
  refine Prod.ext rfl ?_
  simp only [kL, Prod.snd_add, map_add]

variable {Λ c 𝒜}

/-- `kn` after a change by `kL`. -/
lemma kn_add_kL {j : Pr B} {y : (NodedSurface.sigma Y).S} (hy : B.u y ∈ Λ.K j) (w : ℝ × (Fin N → ℝ)) (x : Tgt d) : kn Λ c j y (w + kL Λ c 𝒜 j y x) = kn Λ c j y w + x := by
  obtain ⟨v, h1, h2⟩ := Λ.Θ'_ex j _ hy (c.symm x.2)
  refine Prod.ext (add_assoc _ _ _).symm ?_
  change c (_ + Λ.Θ j _ (w.2 + 𝒜.pr _ _)) = c _ + x.2
  rw [h1, 𝒜.pr_tan, map_add (Λ.Θ j _), Λ.Θ_tan j _ hy, h2, ← add_assoc, map_add c _ (c.symm x.2), c.apply_symm_apply]

/-- `kL` recovers a section from its reading. -/
lemma kL_kn_sub {j : Pr B} {y : (NodedSurface.sigma Y).S} (hy : B.u y ∈ Λ.K j) {w w' : ℝ × (Fin N → ℝ)} (hw : ∃ v : E, w.2 = tanMap E (emC L) (B.u y) v) (hw' : ∃ v : E, w'.2 = tanMap E (emC L) (B.u y) v) :
    kL Λ c 𝒜 j y (kn Λ c j y w' - kn Λ c j y w) = w' - w := by
  obtain ⟨v, hv⟩ := hw
  obtain ⟨v', hv'⟩ := hw'
  refine Prod.ext (add_sub_add_left_eq_sub _ _ _) ?_
  change 𝒜.pr _ (Λ.Θ' j _ (c.symm (c _ - c _))) = w'.2 - w.2
  rw [← map_sub, c.symm_apply_apply, add_sub_add_left_eq_sub, ← map_sub, hv, hv', ← map_sub, Λ.Θ_tan j _ hy, Λ.Θ'_chartD j _ hy, 𝒜.pr_tan]

lemma kn_inj {j : Pr B} {y : (NodedSurface.sigma Y).S} (hy : B.u y ∈ Λ.K j) (𝒜 : Ambient J (emC L)) {w w' : ℝ × (Fin N → ℝ)} (hw : ∃ v : E, w.2 = tanMap E (emC L) (B.u y) v)
    (hw' : ∃ v : E, w'.2 = tanMap E (emC L) (B.u y) v) (h : kn Λ c j y w = kn Λ c j y w') : w = w' := by
  have h1 := kL_kn_sub (c := c) (𝒜 := 𝒜) hy hw hw'
  rw [h, sub_self] at h1
  have h2 : kL Λ c 𝒜 j y 0 = 0 := by have := kL_smul Λ c 𝒜 j y 0 0; rwa [zero_smul, zero_smul] at this
  rw [h2] at h1
  exact (sub_eq_zero.1 h1.symm).symm

/-! ## 3. The fields in the discs -/

lemma ch_pEnd (z : IfacePair B) (b : Bool) : κ (pEnd z b).pt = Λ.ch (.inl z) := by rw [pt_pEnd]; exact Λ.ch_eq (.inl z, b)

lemma gam_pEnd (z : IfacePair B) (b : Bool) : L.γ (pEnd z b).pt = L.γ z.1.1 := by
  cases b
  · rfl
  · exact (L.iface _ _ z.2).symm

lemma covOf_iface (hB : B.IsBuilding 3 (δ.δ 0).δ) (z : IfacePair B) : covOf B z.1.2 = covOf B z.1.1 := by rw [covOf, covOf, hB.orbit_iface _ _ z.2]
lemma perOf_iface (hB : B.IsBuilding 3 (δ.δ 0).δ) (z : IfacePair B) : perOf B z.1.2 = perOf B z.1.1 := by rw [perOf, perOf, hB.orbit_iface _ _ z.2]

variable (Λ c) in
/-- The standard map at an end of an interface pair in the chart. -/
def kStd (z : IfacePair B) : Bool → W4 → ℝ × ℝ → Tgt d
  | false, m => stdEnd (loopR (kLoop Λ c z)) (perOf B z.1.1) (covOf B z.1.1) m.1 m.2.2.1
  | true, m => stdEnd (loopR (kLoop Λ c z)) (-perOf B z.1.1) (-(covOf B z.1.1 : ℤ)) m.2.1 (m.2.2.1 + covOf B z.1.1 * m.2.2.2)

/-- The standard map in terms of the constants of the end. -/
lemma kStd_eq (z : IfacePair B) (b : Bool) (m : NPar B) (p : ℝ × ℝ) :
    kStd Λ c z b (m.1 z) p = ((pEnd z b).sgn * perOf B z.1.1 * p.1 + (pEnd z b).cst m, c (κ (pEnd z b).pt (L.γ (pEnd z b).pt (angE (pEnd z b) (m, p.2))))) := by
  rw [ch_pEnd (Λ := Λ), gam_pEnd]
  cases b
  · refine Prod.ext ?_ ?_
    · change perOf B z.1.1 * p.1 + _ = 1 * _ * _ + _; rw [one_mul]; rfl
    · change c (Λ.ch _ (L.γ z.1.1 _)) = c (Λ.ch _ (L.γ z.1.1 (angE (.inl z) _)))
      rw [angE]
      change c (Λ.ch _ (L.γ z.1.1 _)) = c (Λ.ch _ (L.γ z.1.1 (((1 * (covOf B z.1.1 : ℝ) * p.2 + _ : ℝ)) : S¹)))
      rw [one_mul]; push_cast; rfl
  · refine Prod.ext ?_ ?_
    · change -perOf B z.1.1 * p.1 + _ = -1 * _ * _ + _; rw [neg_one_mul]; rfl
    · change c (Λ.ch _ (L.γ z.1.1 _)) = c (Λ.ch _ (L.γ z.1.1 (angE (.inr (.inl z)) _)))
      rw [angE]
      change c (Λ.ch _ (L.γ z.1.1 _)) = c (Λ.ch _ (L.γ z.1.1 (((-1 * (covOf B z.1.2 : ℝ) * p.2 + _ : ℝ)) : S¹)))
      rw [covOf_iface hB, neg_one_mul]; push_cast; rfl

variable (𝒜) in
/-- **The change of the field in the disc at an end of an interface pair.** -/
theorem fld_sub (z : IfacePair B) (b : Bool) (m m' : NPar B) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    D.fld 𝒜 m' ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (.inl z, b))) p) - D.fld 𝒜 m ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (.inl z, b))) p) =
      β₀ p.1 • kL Λ c 𝒜 (.inl z) ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (.inl z, b))) p) (kStd Λ c z b (m'.1 z) p - kStd Λ c z b (m.1 z) p) := by
  classical
  rw [← pt_pEnd, D.fld_polar 𝒜 _ _ hp, D.fld_polar 𝒜 _ _ hp, ← smul_sub, kStd_eq, kStd_eq]
  congr 1
  rw [D.lam_single', D.lam_single', Λ.link_eq]
  refine Prod.ext ?_ ?_
  · change _ - _ - (_ - _) = _ + _ - (_ + _); ring
  · change _ - _ = 𝒜.pr _ (Λ.Θ' _ _ (c.symm (c _ - c _)))
    rw [← map_sub c, c.symm_apply_apply, ← map_sub, ← map_sub]
    congr 2
    rw [loopDiff, loopDiff, sub_sub_sub_cancel_right]

lemma pairPt_node_notMem (e : FloorNode B) (b : Bool) : pairPt (.inr e, b) ∉ B.punct := by
  cases b
  exacts [nodeL_notMem e, nodeR_notMem e]

lemma pairPt_node_mem (e : FloorNode B) (b : Bool) : pairPt (.inr e, b) ∈ (NodedSurface.sigma Y).nodalPts := (pairPt_mem (.inr e, b)).resolve_left (pairPt_node_notMem e b)

/-- The field vanishes in the discs at the nodal pairs. -/
theorem fld_node (e : FloorNode B) (b : Bool) (m : NPar B) {y : (NodedSurface.sigma Y).S} (hy : y ∈ 𝔅.disc (pairPt (.inr e, b))) : D.fld 𝒜 m y = 0 :=
  D.fld_off 𝒜 m fun e' he => Set.disjoint_left.1 (𝔅.disjoint_disc (Or.inr (pairPt_node_mem e b)) (Or.inl e'.pt_mem) fun h => pairPt_node_notMem e b (h ▸ e'.pt_mem)) hy he

/-! ## 4. The readings -/

variable {h : (endSystem δ hB).IsSmoothCylMap J.Jtilde B.a B.u}

namespace SecSp

variable (D) in
/-- The field `E_n + h`. -/
def tot (ξ : (SecSp 𝒜 h) 0) (y : (NodedSurface.sigma Y).S) : ℝ × (Fin N → ℝ) := D.fld 𝒜 (par ξ) y + val ξ y

lemma tot_tan (ξ : (SecSp 𝒜 h) 0) (y : (NodedSurface.sigma Y).S) : ∃ v : E, (tot D ξ y).2 = tanMap E (emC L) (B.u y) v := by
  obtain ⟨v, hv⟩ := D.fld_tan 𝒜 (par ξ) y
  obtain ⟨v', hv'⟩ := val_tan ξ y
  exact ⟨v + v', by rw [map_add, ← hv, ← hv']; rfl⟩

end SecSp

open Classical in
/-- **The weighted part of the reading.** -/
theorem exists_readR (Λ : PairLink D) (c : F ≃L[ℝ] RN d) (h₀ : IsCenter 𝔅 L v₀) (hs : ZSp.rest v₀ ∈ ((endSystem δ hB).sp (ℝ × RN N) 3 (Nat.le_succ 2)).smooth) (j : Pr B) :
    ∃ R : (SecSp 𝒜 h) 0 → ((endSystem δ hB).sp (Tgt d) 3 (Nat.le_succ 2)) 0, IsScSmooth (E := SecSp 𝒜 h) (F := (endSystem δ hB).sp (Tgt d) 3 (Nat.le_succ 2)) univ R ∧
      ∃ A : NPar B → (NodedSurface.sigma Y).S → F, IsStdFam 𝔅 A (fun e q => Λ.ext j (emC L (L.γ e.pt (angE e q)))) ∧
        ∀ ξ, ∀ y ∉ B.punct, (endSystem δ hB).ev (Tgt d) (Nat.le_succ 2) 0 y (R ξ) =
          (((endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 y (ZSp.rest v₀)).1 + (SecSp.val ξ y).1,
            c (Λ.ext j (emC L (B.u y)) - A (ZSp.par v₀) y + Λ.Θ j (emC L (B.u y)) (SecSp.val ξ y).2)) := by
  obtain rfl : inst = hB.fintypeFree := Subsingleton.elim _ _
  let _ := hB.fintypeFree
  have h2 : 2 ≤ 3 := Nat.le_succ 2
  have hM := isMatched_mapBundle 𝒜 h
  have hem : ContDiff ℝ ∞ (fun x : RN N => Λ.ext j (crdN N x)) := (Λ.smooth_ext j).comp (crdN N).contDiff
  obtain ⟨A, hA⟩ := exists_loopFam (hB := hB) (𝔅 := 𝔅) (g := fun e θ => Λ.ext j (emC L (L.γ e.pt θ))) fun e =>
    hem.comp (g := fun x : RN N => Λ.ext j (crdN N x)) (L.contDiff hB e.pt_mem)
  have hstd := (isStdFam_stdMap (𝔅 := 𝔅) hB L).clm (crdN N).toContinuousLinearMap
  obtain ⟨T₁, hT₁, hT₁v⟩ := exists_superStd hB (δ := δ) h2 hstd hA (Λ.smooth_ext j) isOpen_univ fun e m _ t => rfl
  obtain ⟨T₂, hT₂, hT₂v⟩ := exists_mulOp (G := ℝ × (Fin N → ℝ)) (G' := F) h₀ hs (M := fun q => (Λ.Θ j q).comp (ContinuousLinearMap.snd ℝ ℝ (Fin N → ℝ))) ((Λ.smooth_Θ j).clm_comp contDiff_const)
  obtain ⟨Ti, hTi⟩ := exists_secIncl hM h2
  obtain ⟨k₀, hk₀⟩ := (endSystem δ hB).exists_clmOp h2 ((crdN N).toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ (RN N)))
  obtain ⟨k₁, hk₁⟩ := (endSystem δ hB).exists_clmOp h2 ((ContinuousLinearMap.inl ℝ ℝ (RN d)).comp (ContinuousLinearMap.fst ℝ ℝ (RN N)))
  obtain ⟨k₂, hk₂⟩ := (endSystem δ hB).exists_clmOp h2 ((ContinuousLinearMap.inl ℝ ℝ (RN d)).comp (ContinuousLinearMap.fst ℝ ℝ (Fin N → ℝ)))
  obtain ⟨k₃, hk₃⟩ := (endSystem δ hB).exists_clmOp h2 ((ContinuousLinearMap.inr ℝ ℝ (RN d)).comp c.toContinuousLinearMap)
  have hu := isScDomain_univ (SecSp 𝒜 h)
  have s2 : IsScSmooth (E := SecSp 𝒜 h) (F := sec hM 3 h2) univ SecSp.sect := (ScBanach.prodSndOp (ScBanach.const (NPar B)) (sec hM 3 h2)).isScSmooth (isScDomain_univ _)
  have opS : ∀ {G G' : ScBanach} {g : G 0 → G' 0} (_ : IsScSmooth (E := G) (F := G') univ g) {f : (SecSp 𝒜 h) 0 → G 0}, IsScSmooth (E := SecSp 𝒜 h) (F := G) univ f →
      IsScSmooth (E := SecSp 𝒜 h) (F := G') univ fun p => g (f p) := fun hg _ hf => IsScSmooth.comp hu (isScDomain_univ _) hg hf (mapsTo_univ _ _)
  have op : ∀ {G G' : ScBanach} (U : ScOperator G G'), IsScSmooth (E := G) (F := G') univ (U 0) := fun U => U.isScSmooth (isScDomain_univ _)
  have hc : IsScSmooth (E := SecSp 𝒜 h) (F := (endSystem δ hB).sp F 3 h2) univ fun _ => T₁ (ZSp.par v₀, k₀ 0 (ZSp.rest v₀)) :=
    IsScSmooth.comp hu (Neck.isScDomain_famDom isOpen_univ) hT₁ (IsScSmooth.scPair (F := ScBanach.const (NPar B)) hu
      (isScSmooth_const' (H := ScBanach.const (NPar B)) hu ((ScBanach.const (NPar B)).mem_smooth_iff.2 fun m => ⟨ZSp.par v₀, ScBanach.const_toBase _ m _⟩))
      (isScSmooth_const' hu (op_mem_smooth k₀ hs))) fun f _ => mem_univ _
  refine ⟨fun ξ => (k₁ 0 (ZSp.rest v₀) + k₂ 0 (Ti 0 (SecSp.sect ξ))) + k₃ 0 (T₁ (ZSp.par v₀, k₀ 0 (ZSp.rest v₀)) + T₂ (Ti 0 (SecSp.sect ξ))), ?_, A, hA, fun ξ y hy => ?_⟩
  · exact ((isScSmooth_const' hu (op_mem_smooth k₁ hs)).add hu (opS (op k₂) (opS (op Ti) s2))).add hu
      (opS (op k₃) (hc.add hu (opS hT₂ (opS (op Ti) s2))))
  · rw [map_add, map_add, hk₁, hk₂, hk₃, map_add, hT₁v _ (mem_univ _) _ y hy, hT₂v _ y hy, hk₀, hTi]
    have h3 : emC L (B.u y) = crdN N (stdMap 𝔅 L (ZSp.par v₀) y).2 + crdN N ((endSystem δ hB).ev (ℝ × RN N) h2 0 y (ZSp.rest v₀)).2 := by
      rw [emC_center h₀ hy, mapOf_eq, Prod.snd_add, map_add, add_comm]
    refine Prod.ext ?_ (Eq.trans ?_ (congrArg (fun q => c (Λ.ext j q - A (ZSp.par v₀) y + Λ.Θ j (emC L (B.u y)) (SecSp.val ξ y).2)) h3.symm))
    · change _ + _ + (0 : ℝ) = _; rw [add_zero]; rfl
    · change (0 : RN d) + 0 + _ = _
      rw [add_zero, zero_add]; rfl

/-- The type of the elements of level `0` at the pairs. -/
abbrev El (Λ : PairLink D) (c : F ≃L[ℝ] RN d) (j : Pr B) := (elSc Λ c j) 0

/-- **The reading at an interface pair.** -/
theorem exists_ifRead (Λ : PairLink D) (c : F ≃L[ℝ] RN d) (h₀ : IsCenter 𝔅 L v₀) (hs : ZSp.rest v₀ ∈ ((endSystem δ hB).sp (ℝ × RN N) 3 (Nat.le_succ 2)).smooth) (z : IfacePair B) :
    ∃ rd : (SecSp 𝒜 h) 0 → El Λ c (.inl z), IsScSmooth (E := SecSp 𝒜 h) (F := elSc Λ c (.inl z)) univ rd ∧ (∀ ξ, (rd ξ).1 = (SecSp.par ξ).1 z) ∧
      ∃ s₁ : ℝ, 1 ≤ s₁ ∧ ∀ b ξ, ∀ p : ℝ × ℝ, s₁ ≤ p.1 →
        hlf Λ c (.inl z) b (rd ξ) p = kn Λ c (.inl z) ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (.inl z, b))) p) (SecSp.tot D ξ ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (.inl z, b))) p)) := by
  obtain rfl : inst = hB.fintypeFree := Subsingleton.elim _ _
  let _ := hB.fintypeFree
  have h2 : 2 ≤ 3 := Nat.le_succ 2
  obtain ⟨R, hR, A, hA, hRv⟩ := exists_readR (𝒜 := 𝒜) (h := h) Λ c h₀ hs (.inl z)
  obtain ⟨G, hG, hGv⟩ := exists_ifCut (kOrb Λ c z) (mem_kOrb Λ c z) z
  have m1 := (mem_pts_iff hB).2 (Or.inl (iface_punct z).1)
  have m2 := (mem_pts_iff hB).2 (Or.inl (iface_punct z).2)
  obtain ⟨T, hT⟩ := exists_pairRead (N := d) (𝔅.isDisk hB m1) (𝔅.isDisk hB m2) m1 m2 (w := (kOrb Λ c z).δ) (kOrb Λ c z).δ_pos.le (kOrb Λ c z).δ_mono (fun m => le_rfl)
    (fun m => (congrArg (δ.δ m).δ (hB.orbit_iface _ _ z.2)).le) h2
  have hu := isScDomain_univ (SecSp 𝒜 h)
  have hp1 : IsScSmooth (E := SecSp 𝒜 h) (F := ScBanach.const (NPar B)) univ SecSp.par :=
    (ScBanach.prodFstOp (ScBanach.const (NPar B)) (sec (isMatched_mapBundle 𝒜 h) 3 h2)).isScSmooth hu
  have hz : ∀ {x} (_ : x ∈ B.punct) (v : ((endSystem δ hB).sp (Tgt d) 3 h2) 0), (endSystem δ hB).ev (Tgt d) h2 0 x v = 0 := fun hx v => (EndSystem.ev_mem v).2.1 _ hx
  have hpz : IsScSmooth (E := SecSp 𝒜 h) (F := ScBanach.const W4) univ fun ξ => (SecSp.par ξ).1 z :=
    IsScSmooth.comp (F := ScBanach.const (NPar B)) (G := ScBanach.const W4) hu (isScDomain_univ _)
      (ScOperator.isScSmooth (E := ScBanach.const (NPar B)) (F := ScBanach.const W4) { lvl := fun _ => (ContinuousLinearMap.proj z).comp (ContinuousLinearMap.fst ℝ _ _), incl_comm := fun _ _ => rfl } (isScDomain_univ _))
      hp1 (mapsTo_univ _ _)
  choose s hs' using fun b : Bool => (chart_hol (𝔅 := 𝔅) (pairPt (.inl z, b))).exists_polar_mem ((hB.eventually_punct (pairPt (.inl z, b))).and (eventually_nhdsWithin_of_eventually_nhds (Λ.near (.inl z, b))))
  refine ⟨fun ξ => ((SecSp.par ξ).1 z, T 0 (R ξ) + G (SecSp.par ξ)), hpz.scPair hu ((IsScSmooth.comp hu (isScDomain_univ _) (T.isScSmooth (isScDomain_univ _)) hR (mapsTo_univ _ _)).add hu
    (IsScSmooth.comp hu (isScDomain_univ _) hG hp1 (mapsTo_univ _ _))), fun ξ => rfl, max 1 (max (s false) (s true)), le_max_left _ _, fun b ξ p hp => ?_⟩
  have hp1' : 1 ≤ p.1 := (le_max_left _ _).trans hp
  have hp0 : 0 ≤ p.1 := by linarith
  have hsb : s b ≤ p.1 := by cases b; exacts [((le_max_left _ _).trans (le_max_right _ _)).trans hp, ((le_max_right _ _).trans (le_max_right _ _)).trans hp]
  obtain ⟨-, hy, hyK⟩ := hs' b p hsb
  have hy1 : (NodedSurface.sigma Y).polar (𝔅.chart (pairPt (.inl z, b))) p ∉ B.punct := hy.1
  have hβ1 : β₀ p.1 = 1 := Real.smoothTransition.one_of_one_le hp1'
  have hK := Λ.sub _ (hyK hy1)
  -- the half as the sum of the two parts
  have e1 : hlf Λ c (.inl z) b ((SecSp.par ξ).1 z, T 0 (R ξ) + G (SecSp.par ξ)) p =
      kStd Λ c z b ((SecSp.par ξ).1 z) p + (endSystem δ hB).ev (Tgt d) h2 0 ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (.inl z, b))) p) (R ξ) := by
    cases b
    · refine congrArg₂ (· + ·) rfl (((valP_add_sc _ _ _).trans (congrArg₂ (· + ·) (hT (R ξ) p hp0).1 (hGv (SecSp.par ξ) p hp0).1)).trans ?_)
      rw [hβ1, sub_self, zero_smul, add_zero, hz (iface_punct z).1, sub_zero]; rfl
    · refine congrArg₂ (· + ·) rfl (((valN_add_sc _ _ _).trans (congrArg₂ (· + ·) (hT (R ξ) p hp0).2 (hGv (SecSp.par ξ) p hp0).2)).trans ?_)
      rw [hβ1, sub_self, zero_smul, add_zero, hz (iface_punct z).2, sub_zero]; rfl
  have e2 : SecSp.tot D ξ ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (.inl z, b))) p) = SecSp.val ξ ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (.inl z, b))) p) +
      kL Λ c 𝒜 (.inl z) ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (.inl z, b))) p) (kStd Λ c z b ((SecSp.par ξ).1 z) p - kStd Λ c z b ((ZSp.par v₀).1 z) p) := by
    have h3 := fld_sub (Λ := Λ) (c := c) 𝒜 z b (ZSp.par v₀) (SecSp.par ξ) hp0
    rw [D.fld_zero 𝒜 hy1, sub_zero, hβ1, one_smul] at h3
    rw [SecSp.tot, h3, add_comm]
  rw [e1, e2, kn_add_kL hK, hRv ξ _ hy1]
  -- the standard part at `n₀`
  have e3 : (B.a ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (.inl z, b))) p) : ℝ) =
      ((endSystem δ hB).ev (ℝ × RN N) h2 0 ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (.inl z, b))) p) (ZSp.rest v₀)).1 + (kStd Λ c z b ((ZSp.par v₀).1 z) p).1 := by
    have h4 := congrArg Prod.fst (h₀.1 _ hy1)
    rw [mapOf_eq, ← pt_pEnd, stdMap_polar hB _ _ hp0, hβ1, one_smul] at h4
    rw [kStd_eq, ← pt_pEnd]
    refine h4.symm.trans (congrArg₂ (· + ·) rfl ?_)
    change _ * perOf B (pEnd z b).pt * _ + _ = _
    rw [show perOf B (pEnd z b).pt = perOf B z.1.1 by cases b; exacts [rfl, perOf_iface hB z]]
  have e4 : c (A (ZSp.par v₀) ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (.inl z, b))) p)) = (kStd Λ c z b ((ZSp.par v₀).1 z) p).2 := by
    rw [← pt_pEnd, hA.polar _ _ p hp0, hβ1, one_smul, kStd_eq, ch_pEnd (Λ := Λ)]
    refine congrArg c (Λ.ext_eq _ _ ?_)
    rw [gam_pEnd]; exact Λ.loop z _
  refine Prod.ext ?_ ?_
  · change _ + (_ + _) = _ + _ + (_ - _)
    rw [e3]; ring
  · change _ + c (_ - _ + _) = c (_ + _) + (_ - _)
    rw [map_add, map_sub, e4, map_add]; abel

/-- **The reading at a nodal pair.** -/
theorem exists_ndRead (Λ : PairLink D) (c : F ≃L[ℝ] RN d) (h₀ : IsCenter 𝔅 L v₀) (hs : ZSp.rest v₀ ∈ ((endSystem δ hB).sp (ℝ × RN N) 3 (Nat.le_succ 2)).smooth) (e : FloorNode B) :
    ∃ rd : (SecSp 𝒜 h) 0 → El Λ c (.inr e), IsScSmooth (E := SecSp 𝒜 h) (F := elSc Λ c (.inr e)) univ rd ∧
      ∀ b ξ, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
        hlf Λ c (.inr e) b (rd ξ) p = kn Λ c (.inr e) ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (.inr e, b))) p) (SecSp.tot D ξ ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (.inr e, b))) p)) := by
  have h2 : 2 ≤ 3 := Nat.le_succ 2
  obtain ⟨R, hR, A, hA, hRv⟩ := exists_readR (𝒜 := 𝒜) (h := h) Λ c h₀ hs (.inr e)
  have hn := fun b => (mem_pts_iff hB).2 (Or.inr (pairPt_node_mem e b))
  have o1 := fun b => (hB.orbit_none _).2 (pairPt_node_notMem e b)
  obtain ⟨T, hT⟩ := exists_pairRead (N := d) (𝔅.isDisk hB (hn false)) (𝔅.isDisk hB (hn true)) (hn false) (hn true) (w := δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)
    (fun m => (congrArg (δ.δ m).δ (o1 false).symm).le) (fun m => (congrArg (δ.δ m).δ (o1 true).symm).le) h2
  have hu := isScDomain_univ (SecSp 𝒜 h)
  have hD : s(nodeL e, nodeR e) ∈ (endSystem δ hB).D := ⟨node_mem e, fun z hz => by rw [node_mk] at hz; exact e.2.2 z hz⟩
  refine ⟨fun ξ => ((endSystem δ hB).ev (Tgt d) h2 0 (nodeL e) (R ξ), T 0 (R ξ)), IsScSmooth.scPair (F := ScBanach.const (Tgt d)) hu
    (IsScSmooth.comp hu (isScDomain_univ _) ((endSystem δ hB).isScSmooth_ev _ (isScDomain_univ _)) hR (mapsTo_univ _ _)) (IsScSmooth.comp hu (isScDomain_univ _) (T.isScSmooth (isScDomain_univ _)) hR (mapsTo_univ _ _)), fun b ξ p hp => ?_⟩
  have hyd : (NodedSurface.sigma Y).polar (𝔅.chart (pairPt (.inr e, b))) p ∈ 𝔅.disc (pairPt (.inr e, b)) := polar_mem_disc _ hp
  have hnd : ∀ {z}, z ∈ B.punct → (NodedSurface.sigma Y).polar (𝔅.chart (pairPt (.inr e, b))) p ∉ (𝔅.chart z).symm '' closedBall 0 1 := fun {z} hz h =>
    Set.disjoint_left.1 (𝔅.disjoint_disc (Or.inr (pairPt_node_mem e b)) (Or.inl hz) fun h => pairPt_node_notMem e b (h ▸ hz)) hyd h
  have hy1 : (NodedSurface.sigma Y).polar (𝔅.chart (pairPt (.inr e, b))) p ∉ B.punct := fun hz => hnd hz (𝔅.mem_disc (Or.inl hz))
  have e1 : hlf Λ c (.inr e) b ((endSystem δ hB).ev (Tgt d) h2 0 (nodeL e) (R ξ), T 0 (R ξ)) p =
      (endSystem δ hB).ev (Tgt d) h2 0 ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (.inr e, b))) p) (R ξ) := by
    cases b
    · exact (congrArg₂ (· + ·) rfl (hT (R ξ) p hp).1).trans (add_sub_cancel _ _)
    · refine (congrArg₂ (· + ·) ((EndSystem.ev_mem (R ξ)).2.2.1 _ _ hD) (hT (R ξ) p hp).2).trans (add_sub_cancel _ _)
  rw [e1, hRv ξ _ hy1, SecSp.tot, fld_node e b _ hyd, zero_add]
  have e3 : (B.a ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (.inr e, b))) p) : ℝ) =
      ((endSystem δ hB).ev (ℝ × RN N) h2 0 ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (.inr e, b))) p) (ZSp.rest v₀)).1 := by
    have h4 := congrArg Prod.fst (h₀.1 _ hy1)
    rw [mapOf_eq, stdMap_of_notMem _ fun z hz => hnd hz, add_zero] at h4
    exact h4.symm
  rw [hA.off _ _ fun e' => hnd e'.pt_mem, sub_zero]
  exact Prod.ext (congrArg₂ (· + ·) e3.symm rfl) rfl

end SFT.Filler
