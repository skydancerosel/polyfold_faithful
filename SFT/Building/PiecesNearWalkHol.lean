import SFT.Building.PiecesNearWalkSupport
import SFT.Building.BundleTransitionEnds

/-!
# Nearly holomorphic buildings are holomorphic on the chains of necks and orbit cylinders

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv 1808.07147, Lectures 3, 7, 8, 11 and §18.3; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*,
Geom. Topol. 7 (2003), §5.

Let `q_i → B`, and let `∂̄ q_i` vanish off the cores of the components which are not trivial cylinders.  Then `q_i` is holomorphic in the coordinates of a chain of necks and orbit cylinders, provided that the structures of the domains
of `q_i` are equal to the structure of `B` on the trivial cylinders.

* `FamConv.HolOff C T ℓ₀`: `∂̄ q_i = 0` off the image of the core at the depth `ℓ₀`, for all large `i`; `T` is the union of the trivial cylinders.
* `FamConv.StrFix C T`: the structures on the domains of the `q_i` are equal to the one of `B` on `T`.
* **`FamConv.isJCyl_walk_end`**, **`FamConv.isJCyl_walk_neck`**, **`FamConv.isJCyl_back`**, **`FamConv.midHol`**: the hypotheses on holomorphy in the theorems on the ends and on the necks.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P₀ F₀ : Set (NodedSurface.sigma Y).S} {N : ℕ}

/-- The last cylinder of a chain. -/
lemma IsWalk.exists_last_mem {𝔅 : BuildingDisks B} {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} {d : Bool} {P : orbits H} {γ : EmbeddedLoop E Q} : ∀ {w : List (Step B)} {σ : Step B} {x y : (NodedSurface.sigma Y).S},
    IsWalk 𝔅 L v₀ d P γ x (σ :: w) y → ∃ τ, IsCylStep 𝔅 L v₀ d P γ τ ∧ τ.p = y ∧ τ ∈ σ :: w
  | [], σ, _, _, h => ⟨σ, h.2.1, h.2.2, List.mem_cons_self⟩
  | _ :: _, _, _, _, h => by
    obtain ⟨τ, h1, h2, h3⟩ := IsWalk.exists_last_mem h.2.2
    exact ⟨τ, h1, h2, List.mem_cons_of_mem _ h3⟩

namespace FamConv

variable {𝓕 : BuildingFamily B P₀ F₀} {L : BaseLoops B N} {β : ℝ → ℝ} {v₀ : (ZSp δ hB N) 0} {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ}
  {P : orbits H} {γ : EmbeddedLoop E Q}

/-! ## 1. The hypotheses -/

/-- The parameters of the glued surface of `q_i`. -/
abbrev pp (C : FamConv 𝓕 L β v₀ l αs) (i : ι) : (𝓕.PSp N hB) 0 := 𝓕.parPt (C.r i) (C.a i) (C.P i) (C.v i)

/-- **`∂̄ q_i = 0` off the cores** of the components which are not contained in `T`: `q_i` is holomorphic at all points of its domain, other than punctures and nodal points, which do not come from a point `y ∉ T` off the
discs `{s > ℓ₀}`. -/
def HolOff (C : FamConv 𝓕 L β v₀ l αs) (T : Set (NodedSurface.sigma Y).S) (ℓ₀ : ℝ) : Prop :=
  ∀ᶠ i in l, ∀ ζ, ζ ∉ (𝓕.gluedData (C.pp i) (C.a' i) (C.u' i)).punct → ζ ∉ (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar (C.pp i).1) (𝓕.agrees_parO (C.pp i))).nodalPts →
    ζ ∉ 𝓕.prP (C.pp i) '' coreSet hB 𝓕.𝔅 T ℓ₀ → ∀ v, (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar (C.pp i).1) (𝓕.agrees_parO (C.pp i))).tmap (C.a' i) (C.u' i) ζ
      ((MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar (C.pp i).1) (𝓕.agrees_parO (C.pp i))).j.J ζ v) =
      J.Jtilde (C.u' i ζ) ((MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar (C.pp i).1) (𝓕.agrees_parO (C.pp i))).tmap (C.a' i) (C.u' i) ζ v)

/-- **The structures of the domains of the `q_i` are equal to the one of `B` on `T`.** -/
def StrFix (C : FamConv 𝓕 L β v₀ l αs) (T : Set (NodedSurface.sigma Y).S) : Prop :=
  ∀ᶠ i in l, ∀ c y, (⟨c, y⟩ : (NodedSurface.sigma Y).S) ∈ T → ((𝓕.S.G c).𝔡.j (𝓕.parO (C.pp i) c).1.2).J y = (Y c).j.J y

/-- The conditions on one building `q_i` which are used below. -/
structure Good (C : FamConv 𝓕 L β v₀ l αs) (T : Set (NodedSurface.sigma Y).S) (ℓ₀ : ℝ) (i : ι) : Prop where
  dom : (C.pp i).1 ∈ glueDom hB
  len : ∀ j, pairGl (C.pp i).1 j ≠ 0 → ℓ₀ + 2 < glLength (pairGl (C.pp i).1 j)
  fix : ∀ c y, (⟨c, y⟩ : (NodedSurface.sigma Y).S) ∈ T → ((𝓕.S.G c).𝔡.j (𝓕.parO (C.pp i) c).1.2).J y = (Y c).j.J y
  hol : ∀ y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1), y ∉ (endSystem δ hB).pts → y ∉ coreSet hB 𝓕.𝔅 T ℓ₀ →
    (∀ j b (p : ℝ × ℝ), pairGl (C.pp i).1 j ≠ 0 → 0 ≤ p.1 → y = (NodedSurface.sigma Y).polar (𝓕.𝔅.chart (pairPt (j, b))) p → p.1 < glLength (pairGl (C.pp i).1 j) - ℓ₀) →
      CylHol J.Jtilde (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar (C.pp i).1) (𝓕.agrees_parO (C.pp i))).j (C.a' i) (C.u' i) (𝓕.prP (C.pp i) y)

lemma eventually_dom (C : FamConv 𝓕 L β v₀ l αs) : ∀ᶠ i in l, (C.pp i).1 ∈ glueDom hB := by
  have h1 : Tendsto (fun i => (C.pp i).1) l (𝓝 ((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), ZSp.mk (ZSp.par v₀) 0)) :=
    C.r_lim.prodMk_nhds (C.a_lim.prodMk_nhds (C.P_lim.prodMk_nhds tendsto_const_nhds))
  filter_upwards [h1.eventually ((isOpen_glueOpen hB).mem_nhds (mem_glueDom_of_zero rfl rfl).1), C.r_nonneg] with i h2 h3 using ⟨h2, h3⟩

lemma eventually_pairGl (C : FamConv 𝓕 L β v₀ l αs) (M : ℝ) : ∀ᶠ i in l, ∀ j, pairGl (C.pp i).1 j ≠ 0 → M < glLength (pairGl (C.pp i).1 j) := by
  refine eventually_all.2 fun j => ?_
  rcases j with z | e
  · filter_upwards [C.eventually_len z M, C.eventually_dom, C.rr_nonneg] with i h1 h2 h3 h4
    exact h1 ((h3 z).lt_of_ne' ((pairGl_iface_ne h2).1 h4))
  · exact (tendsto_pi_nhds.1 C.a_lim e).eventually (eventually_lt_glLength M)

/-- The conditions hold for large `i`. -/
theorem eventually_good (C : FamConv 𝓕 L β v₀ l αs) {T : Set (NodedSurface.sigma Y).S} (hT : IsOpen T) {ℓ₀ : ℝ} (hℓ : 0 ≤ ℓ₀) (h : C.HolOff T ℓ₀) (hs : C.StrFix T) : ∀ᶠ i in l, C.Good T ℓ₀ i := by
  filter_upwards [C.eventually_dom, C.eventually_pairGl (ℓ₀ + 2), h, hs, C.iso] with i h1 h2 h3 h4 ⟨hb, _⟩
  have h5 : ∀ j, pairGl (C.pp i).1 j ≠ 0 → ℓ₀ < glLength (pairGl (C.pp i).1 j) := fun j hj => by linarith [h2 j hj]
  refine ⟨h1, h2, h4, fun y hy hy1 hy2 hy3 => ?_⟩
  have hc : IsClosed (𝓕.prP (C.pp i) '' coreSet hB 𝓕.𝔅 T ℓ₀) :=
    ((isClosed_coreSet hT hℓ).isCompact.image_of_continuousOn fun q hq => (MultiDisks.continuousAt_proj (𝓕.agrees_parO (C.pp i)) (coreSet_subset_dom h1 hℓ h5 hq)).continuousWithinAt).isClosed
  have h6 := proj_notMem_special (Q := Q) h1 (𝓕.agrees_parO (C.pp i)) (a' := C.a' i) (u' := C.u' i) hy hy1
  exact hb.cylHol_on J hc.isOpen_compl (fun ζ k1 k2 k3 v => h3 ζ k2 k3 k1 v) (proj_notMem_core h1 (𝓕.agrees_parO (C.pp i)) hℓ h5 hy hy2 hy3) h6.1 h6.2

/-! ## 2. The strips -/

variable {C : FamConv 𝓕 L β v₀ l αs} {T : Set (NodedSurface.sigma Y).S} {ℓ₀ : ℝ} {i : ι}

/-- **`q_i` along a holomorphic strip in `S`.** -/
lemma Good.strip (G : C.Good T ℓ₀ i) (x : (NodedSurface.sigma Y).S) {κ : ℝ × ℝ → (NodedSurface.sigma Y).S} {p : ℝ × ℝ} (h : HolStrip (NodedSurface.sigma Y).j κ p) (h1 : κ p ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1))
    (h2 : κ p ∉ (endSystem δ hB).pts) (h3 : κ p ∉ coreSet hB 𝓕.𝔅 T ℓ₀)
    (h4 : ∀ j b (r : ℝ × ℝ), pairGl (C.pp i).1 j ≠ 0 → 0 ≤ r.1 → κ p = (NodedSurface.sigma Y).polar (𝓕.𝔅.chart (pairPt (j, b))) r → r.1 < glLength (pairGl (C.pp i).1 j) - ℓ₀)
    (h5 : κ p ∈ T ∨ ∃ j b, κ p ∈ 𝓕.𝔅.disc (pairPt (B := B) (j, b))) : TgtHol J L.emb (fun q => C.rdAt i x (κ q)) p := by
  have hk : (MultiDisks.withK fun c => (𝓕.S.G c).𝔡.j (𝓕.parO (C.pp i) c).1.2).j.J (κ p) = (NodedSurface.sigma Y).j.J (κ p) := by
    rcases h5 with h5 | ⟨j, b, h5⟩
    · exact G.fix _ _ h5
    · obtain ⟨c, y, e1, -, -⟩ := pair_piece G.dom j b
      rw [e1, disc_eq (hB := hB)] at h5
      obtain ⟨q, hq, e⟩ := h5
      rw [← e]
      exact 𝓕.agrees_parO (C.pp i) c y q hq
  have h6 : HolStrip (MultiDisks.withK fun c => (𝓕.S.G c).𝔡.j (𝓕.parO (C.pp i) c).1.2).j κ p := h.change hk
  have h7 : HolStrip (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar (C.pp i).1) (𝓕.agrees_parO (C.pp i))).j (fun q => 𝓕.prP (C.pp i) (κ q)) p :=
    HolStrip.comp (M := (MultiDisks.withK fun c => (𝓕.S.G c).𝔡.j (𝓕.parO (C.pp i) c).1.2).S) (M' := (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar (C.pp i).1) (𝓕.agrees_parO (C.pp i))).S) (f := 𝓕.prP (C.pp i)) h6 (MultiDisks.contMDiffAt_proj (𝓕.agrees_parO (C.pp i)) h1) fun v => MultiDisks.D_J (𝓕.agrees_parO (C.pp i)) h1 v
  have h8 := (G.hol _ h1 h2 h3 h4).strip h7
  have h9 : TgtHol J L.emb (fun q => ((C.a' i (𝓕.prP (C.pp i) (κ q)), L.emb (C.u' i (𝓕.prP (C.pp i) (κ q)))) : Tgt N)) p := ⟨_, _, .of_forall fun _ => rfl, h8⟩
  exact (h9.shift (-gluedShift (C.r i) (flo hB x))).congr (.of_forall fun q => Prod.ext (sub_eq_add_neg _ _) rfl)

lemma pairPt_src (d : Bool) (z : IfacePair B) : pairPt (.inl z, !d) = src d z := by cases d <;> rfl

lemma pairPt_dst (d : Bool) (z : IfacePair B) : pairPt (.inl z, d) = dst d z := by cases d <;> rfl

lemma Good.pos_iff (G : C.Good T ℓ₀ i) (z : IfacePair B) : 0 < C.rr z i ↔ pairGl (C.pp i).1 (.inl z) ≠ 0 :=
  ⟨fun h => (pairGl_iface_ne G.dom).2 h.ne', fun h => (G.dom.2 _).lt_of_ne' ((pairGl_iface_ne G.dom).1 h)⟩

/-- `q_i` on the disc at a point of an interface pair. -/
lemma Good.disc (G : C.Good T ℓ₀ i) (a : (NodedSurface.sigma Y).S) (z : IfacePair B) (b : Bool) {p : ℝ × ℝ} (hp : 0 < p.1) (hp' : 0 < C.rr z i → p.1 < C.len z i - ℓ₀) (hℓ : 0 ≤ ℓ₀)
    (hT : (NodedSurface.sigma Y).polar (𝓕.𝔅.chart (pairPt (.inl z, b))) p ∈ T ∨ ℓ₀ < p.1) : TgtHol J L.emb (fun q => C.rdAt i a ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (pairPt (.inl z, b))) q)) p := by
  have hm := pairPt_mem (B := B) (.inl z, b)
  have hh := 𝓕.𝔅.isHolChart hm
  refine G.strip a (holStrip_polar hh.1 (hh.2 (expPolar_mem_ball hp.le))) ?_ ((𝓕.𝔅.isDisk hB ((mem_pts_iff hB).2 hm)).polar_notMem hp.le) ?_ (fun j b' r hj hr e => ?_) (.inr ⟨.inl z, b, polar_mem_disc _ hp.le⟩)
  · by_cases h0 : pairGl (C.pp i).1 (.inl z) = 0
    · refine MultiDisks.core_subset_dom ((offGlued_iff G.dom).1 fun j hj b' h => ?_)
      by_cases e : ((.inl z : IfacePair B ⊕ FloorNode B), b) = (j, b')
      · exact hj ((Prod.mk_inj.1 e).1 ▸ h0)
      · exact Set.disjoint_left.1 (disc_disjoint 𝓕.𝔅 hB e) (polar_mem_disc _ hp.le) h
    · exact polar_mem_dom G.dom h0 hp.le (by have := hp' ((G.pos_iff z).2 h0); change p.1 < C.len z i; linarith)
  · rcases hT with h | h
    · exact fun h' => h'.1 h
    · exact polar_notMem_coreSet ((mem_pts_iff hB).2 hm) h
  · obtain ⟨e1, e2⟩ := polar_inj_pair (hB := hB) hp.le hr e
    obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 e1
    rw [← e2]; exact hp' ((G.pos_iff z).2 hj)

/-- `q_i` on the disc at a free puncture on `T`. -/
lemma Good.free (G : C.Good T ℓ₀ i) (a : (NodedSurface.sigma Y).S) {y : (NodedSurface.sigma Y).S} (hy : y ∈ B.neg ∪ B.pos) {p : ℝ × ℝ} (hp : 0 < p.1)
    (hT : (NodedSurface.sigma Y).polar (𝓕.𝔅.chart y) p ∈ T) : TgtHol J L.emb (fun q => C.rdAt i a ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart y) q)) p := by
  have hm : y ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts := .inl (hy.elim (fun h => .inr (.inl h)) fun h => .inl (.inl h))
  have hh := 𝓕.𝔅.isHolChart hm
  have hn : y ∉ (NodedSurface.sigma Y).nodalPts := fun h => Set.disjoint_left.1 hB.free_nodal (hy.elim (fun h => .inl (.inl h)) .inr) h
  have hd : ∀ j b, (NodedSurface.sigma Y).polar (𝓕.𝔅.chart y) p ∉ 𝓕.𝔅.disc (pairPt (B := B) (j, b)) := fun j b h =>
    Set.disjoint_left.1 (𝓕.𝔅.disjoint_disc hm (pairPt_mem _) fun e => hn (e ▸ ⟨_, pairPt_nodes' j b, Sym2.mem_mk_left _ _⟩)) (polar_mem_disc _ hp.le) h
  exact G.strip a (holStrip_polar hh.1 (hh.2 (expPolar_mem_ball hp.le))) (MultiDisks.core_subset_dom ((offGlued_iff G.dom).1 fun j _ b => hd j b))
    ((𝓕.𝔅.isDisk hB ((mem_pts_iff hB).2 hm)).polar_notMem hp.le) (fun h => h.1 hT) (fun j b r _ hr e => absurd (e ▸ polar_mem_disc _ hr) (hd j b)) (.inl hT)

/-- `q_i` on an orbit cylinder of a chain. -/
lemma Good.cyl (G : C.Good T ℓ₀ i) (hℓ : 0 ≤ ℓ₀) (a : (NodedSurface.sigma Y).S) {d : Bool} {σ : Step B} (h : IsCylStep 𝓕.𝔅 L v₀ d P γ σ) (hT : ∀ q, σ.K q ∈ T) (hK : ∀ q, HolStrip (NodedSurface.sigma Y).j σ.K q) {q : ℝ × ℝ}
    (h0 : 0 ≤ q.1 ∨ C.rr σ.z i = 0) (h1 : q.1 ≤ σ.e.1) : TgtHol J L.emb (fun q => C.rdAt i a (σ.K q)) q := by
  rcases lt_or_ge q.1 0 with h2 | h2
  · have h3 := h0.resolve_left (not_le.2 h2)
    have h4 : TgtHol J L.emb (fun q => C.rdAt i a ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (pairPt (.inl σ.z, d))) q)) (0 - q) := by
      refine G.disc a σ.z d (by change 0 < 0 - q.1; linarith) (fun h => absurd h3 h.ne') hℓ (.inl ?_)
      rw [pairPt_dst, h.discs.low _ (by change 0 ≤ 0 - q.1; linarith)]; exact hT _
    refine h4.reflect.congr ?_
    filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds h2)] with r hr
    rw [pairPt_dst, h.discs.low _ (by change 0 ≤ 0 - r.1; linarith), zero_sub, neg_neg]
  · have h3 := h.discs.core q (by linarith) (by linarith)
    have h5 : ∀ j b (r : ℝ × ℝ), 0 ≤ r.1 → σ.K q = (NodedSurface.sigma Y).polar (𝓕.𝔅.chart (pairPt (B := B) (j, b))) r → r.1 < 2 := fun j b r hr e => by
      by_contra hc
      refine h3 (mem_iUnion₂.2 ⟨pairPt (j, b), (endSystem δ hB).finite_pts.mem_toFinset.2 ((mem_pts_iff hB).2 (pairPt_mem _)), expPolar r, ?_, e.symm⟩)
      rw [mem_closedBall_zero_iff, norm_expPolar', Real.exp_le_exp]
      nlinarith [Real.pi_pos]
    refine G.strip a (hK q) ?_ (fun h' => h3 (pts_subset_deep 𝓕.𝔅 h')) (fun h' => h'.1 (hT q)) (fun j b r hj hr e => (h5 j b r hr e).trans (by linarith [G.len j hj])) (.inl (hT q))
    refine coreSet_subset_dom G.dom (T := ∅) zero_le_two (fun j hj => by linarith [G.len j hj]) ⟨notMem_empty _, fun x hx hx' => h3 ?_⟩
    exact mem_iUnion₂.2 ⟨x, (endSystem δ hB).finite_pts.mem_toFinset.2 hx, image_mono ball_subset_closedBall hx'⟩

/-! ## 3. The chains -/

/-- The two readings of a neck, in the direction `d`, measured from any floor. -/
lemma rd_same_dir (C : FamConv 𝓕 L β v₀ l αs) (d : Bool) (z : IfacePair B) : ∀ᶠ i in l, 0 < C.rr z i → ∀ a (p : ℝ × ℝ), 0 < p.1 → p.1 < C.len z i →
    C.rdAt i a ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (src d z)) p) = C.rdAt i a ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (dst d z)) ((C.len z i, C.twi z i) - p)) := by
  filter_upwards [C.rd_rev d z] with i h h0 a p hp hp'
  exact C.rdAt_base ((h h0 p hp hp').trans (C.rdAt_shift d z h0 _).symm) a

/-- The disc at `y` lies on `T`. -/
def OnT (𝔅 : BuildingDisks B) (T : Set (NodedSurface.sigma Y).S) (y : (NodedSurface.sigma Y).S) : Prop := ∀ q : ℝ × ℝ, 0 ≤ q.1 → (NodedSurface.sigma Y).polar (𝔅.chart y) q ∈ T

/-- `q_i` is holomorphic on the end at `y`, up to the depth `R_i - ℓ₀` if `D_i` holds. -/
def EndHol (C : FamConv 𝓕 L β v₀ l αs) (T : Set (NodedSurface.sigma Y).S) (ℓ₀ : ℝ) (w : List (Step B)) (y : (NodedSurface.sigma Y).S) (D : ι → Prop) (R : ι → ℝ) : Prop :=
  ∀ᶠ i in l, ∀ a (p : ℝ × ℝ), 0 < p.1 → (C.Unbroken i w → D i → p.1 < (C.tot i w).1 + R i - ℓ₀) → (OnT 𝓕.𝔅 T y ∨ ℓ₀ < p.1) → TgtHol J L.emb (fun q => C.rdAt i a (C.walkPt i w y q)) p

/-- The cylinder of the step `σ` lies on `T`, and its coordinate is holomorphic. -/
def CylOn (B : BuildingData H (NodedSurface.sigma Y)) (T : Set (NodedSurface.sigma Y).S) (σ : Step B) : Prop := ∀ q, σ.K q ∈ T ∧ HolStrip (NodedSurface.sigma Y).j σ.K q

lemma _root_.SFT.IsCylStep.onT {d : Bool} {σ : Step B} (h : IsCylStep 𝓕.𝔅 L v₀ d P γ σ) (hT : CylOn B T σ) : OnT 𝓕.𝔅 T σ.p := fun q hq => by rw [h.discs.up q hq]; exact (hT _).1

lemma _root_.SFT.IsCylStep.onT_dst {d : Bool} {σ : Step B} (h : IsCylStep 𝓕.𝔅 L v₀ d P γ σ) (hT : CylOn B T σ) : OnT 𝓕.𝔅 T (dst d σ.z) := fun q hq => by rw [h.discs.low q hq]; exact (hT _).1

/-- **The cylinder of a step and the chain behind it.** -/
theorem EndHol.behind (hℓ : 0 ≤ ℓ₀) (hG : ∀ᶠ i in l, C.Good T ℓ₀ i) {d : Bool} {σ : Step B} (h : IsCylStep 𝓕.𝔅 L v₀ d P γ σ) (hT : CylOn B T σ) {w : List (Step B)} {D : ι → Prop} {R : ι → ℝ} (hw : EndHol C T ℓ₀ w σ.p D R) :
    ∀ᶠ i in l, ∀ a (q : ℝ × ℝ), (0 ≤ q.1 ∨ C.rr σ.z i = 0) → (C.Unbroken i w → D i → q.1 < σ.e.1 + (C.tot i w).1 + R i - ℓ₀) → TgtHol J L.emb (fun q => C.rdAt i a (FamConv.behind σ (C.walkPt i w σ.p) q)) q := by
  filter_upwards [hG, hw, C.behind_start h w 1] with i G h1 h2 a q hq hq'
  rcases le_or_gt q.1 σ.e.1 with h3 | h3
  · refine (G.cyl hℓ a h (fun q => (hT q).1) (fun q => (hT q).2) hq h3).congr ?_
    filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds (show q.1 < σ.e.1 + 1 by linarith))] with r hr
    rw [h2 r (le_of_lt hr)]
  · refine (h1 a (q - σ.e) (by change 0 < q.1 - σ.e.1; linarith) (fun k1 k2 => ?_) (.inl (h.onT hT))).translate.congr ?_
    · have := hq' k1 k2
      change q.1 - σ.e.1 < _; linarith
    · filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds h3)] with r hr
      rw [behind_of_ge (le_of_lt hr)]

/-- **`q_i` is holomorphic on the ends which are continued through a chain.** -/
theorem endHol_walk (hℓ : 0 ≤ ℓ₀) (hG : ∀ᶠ i in l, C.Good T ℓ₀ i) {d : Bool} {D : ι → Prop} {R : ι → ℝ} : ∀ (w : List (Step B)) {x y : (NodedSurface.sigma Y).S}, IsWalk 𝓕.𝔅 L v₀ d P γ x w y → (∀ σ ∈ w, CylOn B T σ) →
    EndHol C T ℓ₀ [] y D R → EndHol C T ℓ₀ w x D R
  | [], x, y, hw, _, hy => by obtain rfl : x = y := hw; exact hy
  | σ :: w, x, y, hw, hT, hy => by
    obtain ⟨rfl, hσ, hw⟩ := hw
    have hTσ := hT σ List.mem_cons_self
    have ih := endHol_walk hℓ hG w hw (fun τ hτ => hT τ (List.mem_cons_of_mem _ hτ)) hy
    filter_upwards [hG, ih.behind hℓ hG hσ hTσ, C.walk_shift hσ w, C.rd_same_dir d σ.z, C.eventually_len σ.z (2 * ℓ₀)] with i G h1 h2 h3 h4 a p hp hp' hx
    by_cases h0 : 0 < C.rr σ.z i
    swap
    · -- the first interface is not glued
      refine (G.disc a σ.z (!d) hp (fun h => absurd h h0) hℓ ?_).congr (.of_forall fun q => by beta_reduce; rw [C.walkPt_disc fun h => absurd h h0, pairPt_src])
      rw [pairPt_src]
      exact hx.imp (fun h => h p hp.le) id
    rcases lt_or_ge p.1 (C.len σ.z i) with h5 | h5
    · have e : (fun q => C.rdAt i a (C.walkPt i (σ :: w) (src d σ.z) q)) =ᶠ[𝓝 p] fun q => C.rdAt i a ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (src d σ.z)) q) := by
        filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds h5)] with q hq
        rw [C.walkPt_disc fun _ => hq]
      refine TgtHol.congr ?_ e
      rcases lt_or_ge p.1 (C.len σ.z i - ℓ₀) with h6 | h6
      · have := G.disc a σ.z (!d) hp (fun _ => h6) hℓ (by rw [pairPt_src]; exact hx.imp (fun h => h p hp.le) id)
        rwa [pairPt_src] at this
      · -- the part of the neck near the cylinder
        have h7 : TgtHol J L.emb (fun q => C.rdAt i a ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (pairPt (.inl σ.z, d))) q)) ((C.len σ.z i, C.twi σ.z i) - p) :=
          G.disc a σ.z d (by change 0 < C.len σ.z i - p.1; linarith) (fun h => by have := h4 h; change C.len σ.z i - p.1 < _; linarith) hℓ
            (.inl (by rw [pairPt_dst]; exact hσ.onT_dst hTσ _ (by change 0 ≤ C.len σ.z i - p.1; linarith)))
        refine h7.reflect.congr ?_
        filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds h5), continuous_fst.continuousAt.eventually (lt_mem_nhds hp)] with q hq hq'
        rw [pairPt_dst]; exact h3 h0 a q hq' hq
    · -- behind the first neck
      have h8 := h1 a (p - (C.len σ.z i, C.twi σ.z i)) (.inl (by change 0 ≤ p.1 - C.len σ.z i; linarith)) (fun k1 k2 => by
        have := hp' (List.forall_mem_cons.2 ⟨h0, k1⟩) k2
        change p.1 < C.len σ.z i + σ.e.1 + (C.tot i w).1 + R i - ℓ₀ at this
        change p.1 - C.len σ.z i < _; linarith)
      refine h8.translate.congr ?_
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hp)] with q hq
      exact C.rdAt_base ((h2 h0 q hq).trans (C.rdAt_shift d σ.z h0 _).symm) a

/-- The last end: an interface pair. -/
theorem endHol_iface (hℓ : 0 ≤ ℓ₀) (hG : ∀ᶠ i in l, C.Good T ℓ₀ i) (z : IfacePair B) (d : Bool) : EndHol C T ℓ₀ [] (src d z) (fun i => 0 < C.rr z i) (C.len z) := by
  filter_upwards [hG] with i G a p hp hp' hx
  refine (G.disc a z (!d) hp (fun h => ?_) hℓ ?_).congr (.of_forall fun q => by beta_reduce; rw [walkPt, pairPt_src])
  · have := hp' (fun _ h => absurd h List.not_mem_nil) h
    simpa [tot] using this
  · rw [pairPt_src]; exact hx.imp (fun h => h p hp.le) id

/-- The last end: a free puncture on `T`. -/
theorem endHol_free (hG : ∀ᶠ i in l, C.Good T ℓ₀ i) {y : (NodedSurface.sigma Y).S} (hy : y ∈ B.neg ∪ B.pos) (hT : OnT 𝓕.𝔅 T y) (R : ι → ℝ) : EndHol C T ℓ₀ [] y (fun _ => False) R := by
  filter_upwards [hG] with i G a p hp _ _
  exact (G.free a hy hp (hT p hp.le)).congr (.of_forall fun q => by beta_reduce; rw [walkPt])

/-- **The end at the upper point of `z`, if an interface is not glued.** -/
theorem tgtHol_back (hℓ : 0 ≤ ℓ₀) (hG : ∀ᶠ i in l, C.Good T ℓ₀ i) (z : IfacePair B) : ∀ (w : List (Step B)) {x : (NodedSurface.sigma Y).S}, IsWalk 𝓕.𝔅 L v₀ true P γ x w z.1.1 → (∀ σ ∈ w, CylOn B T σ) →
    ∀ᶠ i in l, ¬ C.Unbroken' i z w → ∀ a (p : ℝ × ℝ), ℓ₀ < p.1 → TgtHol J L.emb (fun q => C.rdAt i a (C.backPt i z w q)) p
  | [], x, hw, _ => by
    filter_upwards [hG] with i G h0 a p hp
    have h1 : ¬ 0 < C.rr z i := fun h => h0 ⟨fun _ h => absurd h List.not_mem_nil, h⟩
    exact (G.disc a z true (hℓ.trans_lt hp) (fun h => absurd h h1) hℓ (.inr hp)).congr (.of_forall fun q => by beta_reduce; rw [backPt]; rfl)
  | σ :: w, x, hw, hT => by
    obtain ⟨rfl, hσ, hw⟩ := hw
    have hTσ := hT σ List.mem_cons_self
    have hTw := fun τ hτ => hT τ (List.mem_cons_of_mem _ hτ)
    filter_upwards [hG, tgtHol_back hℓ hG z w hw hTw, endHol_walk hℓ hG w hw hTw (endHol_iface hℓ hG z true), C.walk_same z w hw, C.walkPt_start w σ.p 1, C.eventually_tot' z w hw 1 zero_le_one, C.rr_nonneg] with i G h1 h2 h3 h4 h5 h6 h0 a p hp
    by_cases hU : C.Unbroken' i z w
    swap
    · exact (h1 hU a p hp).congr (.of_forall fun q => by beta_reduce; rw [C.backPt_of_lt fun h => absurd h hU])
    have hr : C.rr σ.z i = 0 := ((h6 σ.z).eq_or_lt.resolve_right fun h => h0 (C.unbroken'_cons.2 ⟨h, hU⟩)).symm
    have h7 := h5 hU
    rcases lt_or_ge p.1 (C.tot' i z w).1 with h8 | h8
    · refine (h2 a (C.tot' i z w - p) (by change 0 < (C.tot' i z w).1 - p.1; linarith) (fun _ _ => ?_) (.inl (hσ.onT hTσ))).reflect.congr ?_
      · change (C.tot i w).1 + C.len z i - p.1 < _; linarith
      · filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds h8), continuous_fst.continuousAt.eventually (lt_mem_nhds (hℓ.trans_lt hp))] with q hq hq'
        rw [C.backPt_of_lt fun _ => hq, h3 hU a (C.tot' i z w - q) (by change 0 < (C.tot' i z w).1 - q.1; linarith) (by change (C.tot' i z w).1 - q.1 < _; linarith), sub_sub_cancel]
    · refine (G.cyl hℓ a hσ (fun q => (hTσ q).1) (fun q => (hTσ q).2) (q := σ.e + C.tot' i z w - p) (.inr hr) (by change σ.e.1 + (C.tot' i z w).1 - p.1 ≤ _; linarith)).reflect.congr ?_
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (show (C.tot' i z w).1 - 1 < p.1 by linarith))] with q hq
      rcases lt_or_ge q.1 (C.tot' i z w).1 with h9 | h9
      · have k1 : 0 < (C.tot' i z w - q).1 := by change 0 < (C.tot' i z w).1 - q.1; linarith
        have k2 := h3 hU a (C.tot' i z w - q) k1 (by change (C.tot' i z w).1 - q.1 < _; linarith)
        rw [sub_sub_cancel] at k2
        rw [C.backPt_of_lt fun _ => h9, ← k2, h4 _ (by change (C.tot' i z w).1 - q.1 ≤ 1; linarith), hσ.discs.up _ k1.le]
        congr 2; abel
      · rw [C.backPt_of_ge hU h9]

/-! ## 4. The hypotheses of the theorems on ends and necks -/

lemma behind_per {σ : Step B} {f : ℝ × ℝ → (NodedSurface.sigma Y).S} (hK : ∀ s t, σ.K (s, t + 1) = σ.K (s, t)) (hf : ∀ s t, f (s, t + 1) = f (s, t)) (s t : ℝ) : FamConv.behind σ f (s, t + 1) = FamConv.behind σ f (s, t) := by
  rcases lt_or_ge s σ.e.1 with h | h
  · rw [behind_of_lt (q := (s, t + 1)) h, behind_of_lt (q := (s, t)) h, hK]
  · rw [behind_of_ge (q := (s, t + 1)) h, behind_of_ge (q := (s, t)) h, show ((s, t + 1) - σ.e : ℝ × ℝ) = (s - σ.e.1, t - σ.e.2 + 1) from Prod.ext rfl (by simp only [Prod.snd_sub]; ring), hf]; rfl

lemma walkPt_per (C : FamConv 𝓕 L β v₀ l αs) (i : ι) {d : Bool} : ∀ (w : List (Step B)) {x y : (NodedSurface.sigma Y).S}, IsWalk 𝓕.𝔅 L v₀ d P γ x w y → ∀ s t, C.walkPt i w x (s, t + 1) = C.walkPt i w x (s, t)
  | [], x, _, _, s, t => by rw [walkPt, walkPt]; exact NodedSurface.polar_add_one _ _ s t
  | σ :: w, x, _, hw, s, t => by
    obtain ⟨-, hσ, hw⟩ := hw
    by_cases h : 0 < C.rr σ.z i ∧ C.len σ.z i ≤ s
    · rw [C.walkPt_behind (p := (s, t + 1)) h.1 h.2, C.walkPt_behind (p := (s, t)) h.1 h.2, show ((s, t + 1) - (C.len σ.z i, C.twi σ.z i) : ℝ × ℝ) = (s - C.len σ.z i, t - C.twi σ.z i + 1) from Prod.ext rfl (by simp only [Prod.snd_sub]; ring),
        behind_per hσ.discs.per (walkPt_per C i w hw)]; rfl
    · have h' : 0 < C.rr σ.z i → s < C.len σ.z i := fun h1 => not_le.1 fun h2 => h ⟨h1, h2⟩
      rw [C.walkPt_disc (p := (s, t + 1)) h', C.walkPt_disc (p := (s, t)) h']; exact NodedSurface.polar_add_one _ _ s t

lemma backPt_per (C : FamConv 𝓕 L β v₀ l αs) (i : ι) (z : IfacePair B) {d : Bool} : ∀ (w : List (Step B)) {x y : (NodedSurface.sigma Y).S}, IsWalk 𝓕.𝔅 L v₀ d P γ x w y → ∀ s t, C.backPt i z w (s, t + 1) = C.backPt i z w (s, t)
  | [], _, _, _, s, t => by rw [backPt, backPt]; exact NodedSurface.polar_add_one _ _ s t
  | σ :: w, _, _, hw, s, t => by
    obtain ⟨-, hσ, hw⟩ := hw
    by_cases h : C.Unbroken' i z w ∧ (C.tot' i z w).1 ≤ s
    · rw [C.backPt_of_ge (p := (s, t + 1)) h.1 h.2, C.backPt_of_ge (p := (s, t)) h.1 h.2, ← hσ.discs.per]
      congr 1
      exact Prod.ext rfl (by simp only [Prod.snd_sub]; ring)
    · have h' : C.Unbroken' i z w → s < (C.tot' i z w).1 := fun h1 => not_le.1 fun h2 => h ⟨h1, h2⟩
      rw [C.backPt_of_lt (p := (s, t + 1)) h', C.backPt_of_lt (p := (s, t)) h', backPt_per C i z w hw]

/-- **The ends.**  Let `∂̄ q_i = 0` off the cores.  Then `q_i` is holomorphic on the end at `x`, continued through a chain which ends at a free puncture or at an interface which is not glued, for `s > ℓ₀`. -/
theorem isJCyl_walk_end (C : FamConv 𝓕 L β v₀ l αs) (hTo : IsOpen T) (hℓ : 0 ≤ ℓ₀) (h : C.HolOff T ℓ₀) (hs : C.StrFix T) {d : Bool} {w : List (Step B)} {z₀ : IfacePair B} {y : (NodedSurface.sigma Y).S}
    (hw : IsWalk 𝓕.𝔅 L v₀ d P γ (src d z₀) w y) (hT : ∀ σ ∈ w, CylOn B T σ) (hst : C.IsStop d w y) : ∀ᶠ i in l, IsJCyl J (Ioi ℓ₀) (C.walkA w (src d z₀) i) (C.walkU w (src d z₀) i) := by
  have hG := C.eventually_good hTo hℓ h hs
  have key : ∀ {D : ι → Prop} {R : ι → ℝ}, EndHol C T ℓ₀ [] y D R → (∀ᶠ i in l, C.Unbroken i w → ¬ D i) → ∀ᶠ i in l, IsJCyl J (Ioi ℓ₀) (C.walkA w (src d z₀) i) (C.walkU w (src d z₀) i) := fun {D R} h1 h2 => by
    filter_upwards [endHol_walk hℓ hG w hw hT h1, h2] with i h3 h4
    exact isJCyl_of_curveHol (fun p hp => (h3 (src d z₀) p (hℓ.trans_lt hp) (fun k1 k2 => absurd k2 (h4 k1)) (.inr hp)).curveHol L.embedding.injective)
      (fun s t => by unfold walkA; rw [walkPt_per C i w hw]) fun s t => by unfold walkU; rw [walkPt_per C i w hw]
  cases hst with
  | free hy hd =>
    refine key (endHol_free hG hy ?_ (fun _ => 0)) (.of_forall fun _ _ h => h)
    cases w with
    | nil =>
      obtain rfl : src d z₀ = y := hw
      exact absurd (show src d z₀ ∈ (NodedSurface.sigma Y).nodalPts by rw [← pairPt_src]; exact ⟨_, pairPt_nodes' (.inl z₀) _, Sym2.mem_mk_left _ _⟩)
        (Set.disjoint_left.1 hB.free_nodal (hy.elim (fun h => .inl (.inl h)) .inr))
    | cons σ w =>
      obtain ⟨τ, hτ, e, hm⟩ := hw.exists_last_mem
      rw [← e]; exact hτ.onT (hT τ hm)
  | broken z hy hz => subst hy; exact key (endHol_iface hℓ hG z d) (hz.mono fun i h1 h2 h3 => h3.ne' (h1 h2))

/-- **The long necks**, read from `x`. -/
theorem isJCyl_walk_neck (C : FamConv 𝓕 L β v₀ l αs) (hTo : IsOpen T) (hℓ : 0 ≤ ℓ₀) (h : C.HolOff T ℓ₀) (hs : C.StrFix T) {w : List (Step B)} {z₀ z : IfacePair B} (hw : IsWalk 𝓕.𝔅 L v₀ true P γ z₀.1.1 w z.1.1)
    (hT : ∀ σ ∈ w, CylOn B T σ) {ρ : ι → ℝ} (hρ : ∀ᶠ i in l, IsChainPar (C.chainPar i z w) (ρ i)) :
    ∀ᶠ i in l, IsJCyl J (cylI (ℓ₀ : WithBot ℝ) (cylTop (0 < ρ i) ℓ₀ (C.tot' i z w).1)) (C.walkA w z₀.1.1 i) (C.walkU w z₀.1.1 i) := by
  have hG := C.eventually_good hTo hℓ h hs
  filter_upwards [endHol_walk hℓ hG w hw hT (endHol_iface hℓ hG z true), hρ, C.rr_nonneg] with i h3 h4 h5
  refine isJCyl_of_curveHol (fun p hp => ?_) (fun s t => by unfold walkA; rw [walkPt_per C i w hw]) fun s t => by unfold walkU; rw [walkPt_per C i w hw]
  obtain ⟨k1, k2⟩ := mem_cylI_top.1 hp
  exact (h3 z₀.1.1 p (hℓ.trans_lt k1) (fun k3 k4 => k2 ((C.pos_iff h5 h4).2 ⟨k3, k4⟩)) (.inr k1)).curveHol L.embedding.injective

/-- **The end at the upper point**, if an interface of the chain is not glued. -/
theorem isJCyl_back (C : FamConv 𝓕 L β v₀ l αs) (hTo : IsOpen T) (hℓ : 0 ≤ ℓ₀) (h : C.HolOff T ℓ₀) (hs : C.StrFix T) {w : List (Step B)} {x : (NodedSurface.sigma Y).S} {z : IfacePair B} (hw : IsWalk 𝓕.𝔅 L v₀ true P γ x w z.1.1)
    (hT : ∀ σ ∈ w, CylOn B T σ) {ρ : ι → ℝ} (hρ : ∀ᶠ i in l, IsChainPar (C.chainPar i z w) (ρ i)) : ∀ᶠ i in l, ρ i = 0 → IsJCyl J (Ioi ℓ₀) (C.backA z w i) (C.backU z w i) := by
  have hG := C.eventually_good hTo hℓ h hs
  filter_upwards [tgtHol_back hℓ hG z w hw hT, hρ, C.rr_nonneg] with i h3 h4 h5 h6
  exact isJCyl_of_curveHol (fun p hp => (h3 (fun h7 => ((C.pos_iff h5 h4).2 h7).ne' h6) z.1.2 p hp).curveHol L.embedding.injective)
    (fun s t => by unfold backA; rw [backPt_per C i z w hw]) fun s t => by unfold backU; rw [backPt_per C i z w hw]

/-- **The components between two interfaces which are not glued.** -/
theorem midHol (C : FamConv 𝓕 L β v₀ l αs) (hTo : IsOpen T) (hℓ : 0 ≤ ℓ₀) (h : C.HolOff T ℓ₀) (hs : C.StrFix T) (z : IfacePair B) : ∀ {w : List (Step B)} {x : (NodedSurface.sigma Y).S}, IsWalk 𝓕.𝔅 L v₀ true P γ x w z.1.1 →
    (∀ σ ∈ w, CylOn B T σ) → MidHol (J := J) C z w
  | [], _, _, _ => .of_forall fun i w₁ σ w₂ e => by simp at e
  | σ :: w, _, hw, hT => by
    have hG := C.eventually_good hTo hℓ h hs
    obtain ⟨-, hσ, hw⟩ := hw
    have hTσ := hT σ List.mem_cons_self
    have hTw := fun τ hτ => hT τ (List.mem_cons_of_mem _ hτ)
    filter_upwards [midHol C hTo hℓ h hs z hw hTw, (endHol_walk hℓ hG w hw hTw (endHol_iface hℓ hG z true)).behind hℓ hG hσ hTσ] with i h1 h2 w₁ τ w₂ e h3 h4
    cases w₁ with
    | cons τ' w₁ => exact h1 w₁ τ w₂ (List.cons.inj e).2 h3 h4
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact isJCyl_of_curveHol (fun p _ => (h2 (dst true σ.z) p (.inr h3) fun k1 k2 => absurd ⟨k1, k2⟩ h4).curveHol L.embedding.injective)
        (fun s t => by unfold midA; rw [behind_per hσ.discs.per (walkPt_per C i w hw)]) fun s t => by unfold midU; rw [behind_per hσ.discs.per (walkPt_per C i w hw)]

end FamConv

end SFT
