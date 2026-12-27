import SFT.Orientation.FloorsSplit
import SFT.Orientation.MapUnion
import SFT.Orientation.FloorMove

/-!
# The operator of a disjoint union of two floors

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), Proposition 1.7.1 and §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4.

The surface of a map `(a, u)` is divided into parts `𝒰` which are open and closed and respect the nodal pairs. The data at the punctures of the parts are the restrictions of those of the surface.

* **`exists_domS`**, `domS`: the pairs (constants, section) on the parts give those on the surface: `domS (q) (y) = q_i (y)` for `y` in the part `i`.
* `DomainVar.restr`, `varForm_part`: the variations of the parts, if the parameters of the variations are divided in the same way, and their forms.
* `FloorLevels.restr`, `PointCon.restr`: the levels and the constraints on a part which is a union of floors.
* **`cutPair_floors`**, `near_floors`: the operator with variations, constraints and levels of the surface is the pair of those of the two parts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {I : Type} [Fintype I] (𝒰 : W.Partition I) {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] [∀ i, Fintype (𝒰.sys i).Γ]
  (ho : HasOrbitEnds W J a u) (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)

include h in
/-- The restriction of the map to a part. -/
theorem EndSystem.Partition.restr_map (i : I) : (𝒰.sys i).IsSmoothCylMap J.Jtilde (fun y => a (𝒰.val i y)) (fun y => u (𝒰.val i y)) := h.restr (𝒰.sat i) (hU := 𝒰.closed i)

include ho in
theorem EndSystem.Partition.restr_ends (i : I) : HasOrbitEnds (𝒰.sys i) J (fun y => a (𝒰.val i y)) (fun y => u (𝒰.val i y)) :=
  (OrbitData.exists_of_ends ho).elim fun 𝒪 => (𝒰.orbits 𝒪 i).hasOrbitEnds

/-! ## 1. The sections with constants -/

include ho in
/-- **The pairs (constants, section) on the parts are the pairs on the surface.** -/
theorem exists_domS : ∃ S : (∀ i, Dom ((𝒰.sys i).Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 (𝒰.restr_map h i)) hℓ) ≃L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ,
    ∀ q i, ∀ y ∉ (𝒰.sys i).pts, fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (𝒰.val i y) (S q) = fullEv m (isMatched_mapBundle 𝒜 (𝒰.restr_map h i)) ((𝒰.choice D₀ i).fields 𝒜 (𝒰.restr_map h i)) hℓ y (q i) := by
  classical
  have hs : ∀ i (y : (𝒰.surf i).S), y ∈ (𝒰.sys i).pts ↔ 𝒰.val i y ∈ W.pts := fun i y => pts_restr (𝒰.sat i)
  have sp := isSplit_map 𝒜 h 𝒰
  let hB' : ∀ i, (mapBundle 𝒜 (𝒰.restr_map h i)).IsMatched := fun i => isMatched_mapBundle 𝒜 (𝒰.restr_map h i)
  have inj₀ : ∀ x x' : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ, (∀ y ∉ W.pts, fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y x = fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y x') → x = x' := fun x x' e =>
    sub_eq_zero.1 (fullEv_injective ho fun y hy => by rw [map_sub, e y hy, sub_self])
  have inj₁ : ∀ i, ∀ x x' : Dom ((𝒰.sys i).Γ → ℝ × ℝ) m (hB' i) hℓ, (∀ y ∉ (𝒰.sys i).pts, fullEv m (hB' i) ((𝒰.choice D₀ i).fields 𝒜 (𝒰.restr_map h i)) hℓ y x = fullEv m (hB' i) ((𝒰.choice D₀ i).fields 𝒜 (𝒰.restr_map h i)) hℓ y x') → x = x' := fun i x x' e =>
    sub_eq_zero.1 (fullEv_injective (𝒰.restr_ends ho i) fun y hy => by rw [map_sub, e y hy, sub_self])
  obtain ⟨S, hS⟩ := CylEnd.exists_equiv (E := ∀ i, Dom ((𝒰.sys i).Γ → ℝ × ℝ) m (hB' i) hℓ) (E' := Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) (V := ℝ × (ι → ℝ)) (Y := Σ i, {y : (𝒰.surf i).S // y ∉ (𝒰.sys i).pts})
    (fun q => fullEv m (hB' q.1) ((𝒰.choice D₀ q.1).fields 𝒜 (𝒰.restr_map h q.1)) hℓ q.2.1 ∘L ContinuousLinearMap.proj q.1) (fun q => fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (𝒰.val q.1 q.2.1))
    (fun x x' e => funext fun i => inj₁ i _ _ fun y hy => e ⟨i, y, hy⟩)
    (fun x x' e => inj₀ _ _ fun y hy => by obtain ⟨i, y, rfl⟩ := 𝒰.exists_val y; exact e ⟨i, y, fun h' => hy ((hs i y).1 h')⟩)
    (fun x => by
      -- the constants, and the sections corrected by the difference of the fields
      let z : W.Γ → ℝ × ℝ := 𝒰.constE.symm fun i => (x i).1
      have hz : ∀ i, 𝒰.constE z i = (x i).1 := fun i => congrFun (𝒰.constE.apply_symm_apply _) i
      choose r hr hr' using fun i => 𝒰.exists_sub_choice 𝒜 h D₀ z i (hℓ.trans (Nat.le_succ ℓ)) m
      choose w hw using fun i => exists_sec (hB' i) (hr i)
      refine ⟨(z, sp.secS (isMatched_mapBundle 𝒜 h) hB' (hℓ.trans (Nat.le_succ ℓ)) m fun i => (x i).2 - w i), fun q => ?_⟩
      obtain ⟨i, y, hy⟩ := q
      change fullEv m _ _ hℓ (𝒰.val i y) _ = fullEv m _ _ hℓ y (x i)
      rw [fullEv_apply, fullEv_apply, sp.secS_apply, map_sub, hw, hr' i y hy, hz]
      abel)
    (fun x => by
      choose r hr hr' using fun i => 𝒰.exists_sub_choice 𝒜 h D₀ x.1 i (hℓ.trans (Nat.le_succ ℓ)) m
      choose w hw using fun i => exists_sec (hB' i) (hr i)
      refine ⟨fun i => (𝒰.constE x.1 i, (sp.secS (isMatched_mapBundle 𝒜 h) hB' (hℓ.trans (Nat.le_succ ℓ)) m).symm x.2 i + w i), fun q => ?_⟩
      obtain ⟨i, y, hy⟩ := q
      change fullEv m _ _ hℓ y _ = fullEv m _ _ hℓ (𝒰.val i y) x
      have e := sp.secS_apply (isMatched_mapBundle 𝒜 h) hB' (hℓ.trans (Nat.le_succ ℓ)) ((sp.secS (isMatched_mapBundle 𝒜 h) hB' (hℓ.trans (Nat.le_succ ℓ)) m).symm x.2) i y
      rw [ContinuousLinearEquiv.apply_symm_apply] at e
      rw [fullEv_apply, fullEv_apply]
      change sev (hB' i) (hℓ.trans (Nat.le_succ ℓ)) m y ((sp.secS (isMatched_mapBundle 𝒜 h) hB' (hℓ.trans (Nat.le_succ ℓ)) m).symm x.2 i + w i) + _ = _
      rw [map_add, ← e, hw, hr' i y hy, add_assoc]
      change _ + ((D₀.fields 𝒜 h).X x.1 (𝒰.val i y) - ((𝒰.choice D₀ i).fields 𝒜 (𝒰.restr_map h i)).X (𝒰.constE x.1 i) y + ((𝒰.choice D₀ i).fields 𝒜 (𝒰.restr_map h i)).X (𝒰.constE x.1 i) y) = _
      abel)
  exact ⟨S, fun q i y hy => hS q ⟨i, y, hy⟩⟩

/-- **The pairs (constants, section) on the parts as pairs on the surface**, for the restricted data at the punctures. -/
def domS : (∀ i, Dom ((𝒰.sys i).Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 (𝒰.restr_map h i)) hℓ) ≃L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ := (exists_domS 𝒰 𝒜 h ho D₀ hℓ m).choose

theorem domS_apply (q) (i : I) {y : (𝒰.surf i).S} (hy : y ∉ (𝒰.sys i).pts) :
    fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (𝒰.val i y) (domS 𝒰 𝒜 h ho D₀ hℓ m q) = fullEv m (isMatched_mapBundle 𝒜 (𝒰.restr_map h i)) ((𝒰.choice D₀ i).fields 𝒜 (𝒰.restr_map h i)) hℓ y (q i) :=
  (exists_domS 𝒰 𝒜 h ho D₀ hℓ m).choose_spec q i y hy

/-! ## 2. The variations -/

namespace EndSystem.Partition

/-- The inclusion of a part. -/
def emb [T2Space X.S] (p : ∀ i, (𝒰.surf i).S) (i : I) : HolEmb (𝒰.surf i).j X.j := HolEmb.ofOpens X.j (𝒰.U i) (p i)

variable (p : ∀ i, (𝒰.surf i).S)

theorem tf_emb (i : I) (y : (𝒰.surf i).S) : tf (𝒰.emb p i).f y = ContinuousLinearMap.id ℝ E2 := mfderiv_opens_val (U := 𝒰.U i) y

theorem pull_val (A : Omega01 X.j) (i : I) (y : (𝒰.surf i).S) : ((𝒰.emb p i).pullΩ A).val y = A.val (𝒰.val i y) := ContinuousLinearMap.ext fun v => by
  have h := (𝒰.emb p i).tf_pullΩ A y v
  rw [𝒰.tf_emb p i y] at h
  exact h

theorem emb_surj (x : X.S) : ∃ i y, (𝒰.emb p i).f y = x := 𝒰.exists_val x

theorem emb_disj (i i' : I) (y y') (h : (𝒰.emb p i).f y = (𝒰.emb p i').f y') : i = i' := 𝒰.val_congr (fun i _ => i) h

theorem omega_ext {A B : Omega01 X.j} (h : ∀ i, (𝒰.emb p i).pullΩ A = (𝒰.emb p i).pullΩ B) : A = B := Omega01.ext fun x v => by
  obtain ⟨i, y, rfl⟩ := 𝒰.exists_val x
  rw [← 𝒰.pull_val p A, ← 𝒰.pull_val p B, h i]

end EndSystem.Partition

section Variations

variable [DecidableEq I] [Nonempty I] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {V' : I → Type} [∀ i, NormedAddCommGroup (V' i)] [∀ i, NormedSpace ℝ (V' i)] {Z : Set X.S} (p : ∀ i, (𝒰.surf i).S)

/-- **The variations on a part.** The parameters are divided as `κ : ∏ V_i ≅ V`, and on the part `i` the variation depends only on the parameter in `V_i`. -/
def DomainVar.restr (𝒱 : DomainVar X.j Z V) (κ : (∀ i, V' i) ≃L[ℝ] V) (hκ : ∀ v i (y : (𝒰.surf i).S), (𝒱.A (κ v)).val (𝒰.val i y) = (𝒱.A (κ (Pi.single i (v i)))).val (𝒰.val i y)) (i : I) : DomainVar (𝒰.surf i).j (𝒰.val i ⁻¹' Z) (V' i) where
  A := ((𝒰.emb p i).pullΩ.restrictScalars ℝ) ∘ₗ 𝒱.A ∘ₗ (κ : (∀ i, V' i) →ₗ[ℝ] V) ∘ₗ LinearMap.single ℝ V' i
  off v y hy := by
    have h1 : ∀ᶠ z in map (pval (𝒰.closed i)) (𝓝 y), (𝒱.A (κ (Pi.single i v))).val z = 0 := by
      rw [isOpenEmbedding_pval.map_nhds_eq y]; exact 𝒱.off _ _ hy
    exact (eventually_map.1 h1).mono fun z hz => (𝒰.pull_val p _ i z).trans hz
  bij := by
    have : ∀ i, Nonempty (𝒰.surf i).S := fun i => ⟨p i⟩
    have : Nonempty X.S := ⟨𝒰.val (Classical.arbitrary I) (p _)⟩
    have hb := SFT.bijective_pullH (X := X.conn) (Z := fun i => (𝒰.surf i).conn) (k := X.j) (k' := fun i => (𝒰.surf i).j) (𝒰.emb p) (𝒰.emb_surj p) (𝒰.emb_disj p) (P := Z) (P' := fun i => 𝒰.val i ⁻¹' Z) (fun i => rfl) (fun i y hy => hy)
    have hF := hb.comp (𝒱.bij.comp κ.bijective)
    -- the class on the part `i` depends only on `v_i`
    let f : ∀ i, V' i → General.H1 (𝒰.surf i).j (𝒰.val i ⁻¹' Z) := fun i v => General.H1.mk (𝒰.surf i).j (𝒰.val i ⁻¹' Z) ((𝒰.emb p i).pullΩ (𝒱.A (κ (Pi.single i v))))
    have hf : Bijective fun (v : ∀ i, V' i) i => f i (v i) := by
      refine (congrArg Bijective (funext fun v => funext fun i => ?_)).mp hF
      exact congrArg (General.H1.mk (𝒰.surf i).j (𝒰.val i ⁻¹' Z)) (Omega01.ext fun y w => congrArg (fun T : E2 →L[ℝ] E2 => T w) ((𝒰.pull_val p _ i y).trans ((hκ v i y).trans (𝒰.pull_val p _ i y).symm)))
    change Bijective (f i)
    constructor
    · intro v w e
      have h1 := hf.1 (a₁ := Pi.single i v) (a₂ := Pi.single i w) (funext fun j => by
        by_cases hj : j = i
        · subst hj; simpa only [Pi.single_eq_same] using e
        · simp only [Pi.single_eq_of_ne hj])
      simpa only [Pi.single_eq_same] using congrFun h1 i
    · intro b
      obtain ⟨v, hv⟩ := hf.2 (Function.update (fun j => f j 0) i b)
      exact ⟨v i, (congrFun hv i).trans (Function.update_self (β := fun j => General.H1 (𝒰.surf j).j (𝒰.val j ⁻¹' Z)) i b _)⟩

theorem DomainVar.restr_val (𝒱 : DomainVar X.j Z V) (κ : (∀ i, V' i) ≃L[ℝ] V) (hκ : ∀ v i (y : (𝒰.surf i).S), (𝒱.A (κ v)).val (𝒰.val i y) = (𝒱.A (κ (Pi.single i (v i)))).val (𝒰.val i y)) (v : ∀ i, V' i) (i : I) (y : (𝒰.surf i).S) :
    ((DomainVar.restr 𝒰 p 𝒱 κ hκ i).A (v i)).val y = (𝒱.A (κ v)).val (𝒰.val i y) := (𝒰.pull_val p _ i y).trans (hκ v i y).symm

include h in
/-- **The form of a variation on a part.** -/
theorem varForm_part {A : X.S → E2 →L[ℝ] E2} {i : I} {A' : (𝒰.surf i).S → E2 →L[ℝ] E2} {y : (𝒰.surf i).S} (hA : A (𝒰.val i y) = A' y) (hy : y ∉ (𝒰.sys i).pts) :
    varForm 𝒜 a u A (𝒰.val i y) = varForm 𝒜 (fun y => a (𝒰.val i y)) (fun y => u (𝒰.val i y)) A' y := by
  have h1 : tanA (X := 𝒰.surf i) Φ (fun y => a (𝒰.val i y)) (fun y => u (𝒰.val i y)) y = tanA Φ a u (𝒰.val i y) :=
    NodedSurface.d_part ((smooth_mapA 𝒜 h fun h' => hy ((pts_restr (𝒰.sat i)).2 h')).mdifferentiableAt (by simp))
  unfold varForm varPre
  rw [hA, h1]; rfl

end Variations

/-! ## 3. The levels and the constraints -/

section Levels

variable {K : Type} (ϖ : K → I) {P : Type} {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)]

variable {𝒰 ϖ} in
/-- **The levels on a part** which is the union of the floors `k` with `ϖ (k) = i`. -/
def FloorLevels.restr (𝓁 : FloorLevels W K) (hϖ : ∀ x i, x ∈ 𝒰.U i ↔ ϖ (𝓁.fl x) = i) (i : I) : FloorLevels (𝒰.sys i) {k // ϖ k = i} where
  fl y := ⟨𝓁.fl (𝒰.val i y), (hϖ _ i).1 (pval_mem y)⟩
  clopen k := by
    have e : (fun y => (⟨𝓁.fl (𝒰.val i y), (hϖ _ i).1 (pval_mem y)⟩ : {k // ϖ k = i})) ⁻¹' {k} = 𝒰.val i ⁻¹' (𝓁.fl ⁻¹' {k.1}) := ext fun y => Subtype.ext_iff
    rw [e]; exact (𝓁.clopen k.1).preimage continuous_pval
  pair x y hxy := Subtype.ext (𝓁.pair _ _ hxy)
  Υ k := (𝓁.Υ k.1).preimage (𝒰.val i) pval_injective.injOn
  nonempty k := by
    obtain ⟨x, hx⟩ := 𝓁.nonempty k.1
    obtain ⟨y, rfl⟩ := exists_pval (hU := 𝒰.closed i) ((hϖ x i).2 ((congrArg ϖ (𝓁.floor _ x hx)).trans k.2))
    exact ⟨y, Finset.mem_preimage.2 hx⟩
  floor k x hx := Subtype.ext (𝓁.floor _ _ (Finset.mem_preimage.1 hx))
  off k x hx h' := 𝓁.off _ _ (Finset.mem_preimage.1 hx) ((pts_restr (𝒰.sat i)).1 h')
  cyl := 𝒰.val i ⁻¹' 𝓁.cyl
  cyl_clopen := 𝓁.cyl_clopen.preimage continuous_pval
  cyl_pair x y hxy := 𝓁.cyl_pair _ _ hxy
  cyl_anchor k x hx := 𝓁.cyl_anchor _ _ (Finset.mem_preimage.1 hx)

variable {𝒰 ϖ} (𝓁 : FloorLevels W K) (hϖ : ∀ x i, x ∈ 𝒰.U i ↔ ϖ (𝓁.fl x) = i)

theorem FloorLevels.restr_lvl (ξ : X.S → ℝ × (ι → ℝ)) (i : I) (k : {k // ϖ k = i}) : (𝓁.restr hϖ i).lvl (fun y => ξ (𝒰.val i y)) k = 𝓁.lvl ξ k.1 := by
  have e : 𝓁.Υ k.1 = ((𝓁.restr hϖ i).Υ k).map ⟨𝒰.val i, pval_injective⟩ := Finset.ext fun x => by
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨y, rfl⟩ := exists_pval (hU := 𝒰.closed i) ((hϖ x i).2 ((congrArg ϖ (𝓁.floor _ x hx)).trans k.2))
      exact Finset.mem_map.2 ⟨y, (Finset.mem_preimage (hf := pval_injective.injOn)).2 hx, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
      exact (Finset.mem_preimage (hf := pval_injective.injOn)).1 hy
  rw [FloorLevels.lvl, FloorLevels.lvl, e, Finset.card_map, Finset.sum_map]; rfl

variable {𝓁} in
/-- **The constraints on a part.** -/
def PointCon.restr (𝒦 : PointCon 𝓁 ι P N) (i : I) : PointCon (𝓁.restr hϖ i) ι {p // ϖ (𝓁.fl (𝒦.pt p)) = i} fun p => N p.1 :=
  have hp : ∀ p : {p // ϖ (𝓁.fl (𝒦.pt p)) = i}, 𝒰.val i (exists_pval (hU := 𝒰.closed i) ((hϖ (𝒦.pt p.1) i).2 p.2)).choose = 𝒦.pt p.1 := fun p => (exists_pval (hU := 𝒰.closed i) ((hϖ (𝒦.pt p.1) i).2 p.2)).choose_spec
  { pt := fun p => (exists_pval (hU := 𝒰.closed i) ((hϖ (𝒦.pt p.1) i).2 p.2)).choose
    inj := fun p p' e => Subtype.ext (𝒦.inj ((hp p).symm.trans ((congrArg (𝒰.val i) e).trans (hp p'))))
    off := fun p h' => 𝒦.off p.1 (hp p ▸ (pts_restr (𝒰.sat i)).1 h')
    anchor := fun p k h' => 𝒦.anchor p.1 k.1 (hp p ▸ (Finset.mem_preimage (hf := pval_injective.injOn)).1 h')
    L := fun p => 𝒦.L p.1
    inv := fun p h' => 𝒦.inv p.1 fun h1 => h' (show 𝒰.val i _ ∈ 𝓁.cyl from (hp p).symm ▸ h1) }

variable {𝓁} in
theorem PointCon.restr_pt (𝒦 : PointCon 𝓁 ι P N) (i : I) (p : {p // ϖ (𝓁.fl (𝒦.pt p)) = i}) : 𝒰.val i ((𝒦.restr hϖ i).pt p) = 𝒦.pt p.1 := (exists_pval (hU := 𝒰.closed i) ((hϖ (𝒦.pt p.1) i).2 p.2)).choose_spec

variable {𝓁} in
theorem PointCon.restr_conF (𝒦 : PointCon 𝓁 ι P N) (ξ : X.S → ℝ × (ι → ℝ)) (i : I) (p : {p // ϖ (𝓁.fl (𝒦.pt p)) = i}) : (𝒦.restr hϖ i).conF (fun y => ξ (𝒰.val i y)) p = 𝒦.conF ξ p.1 := by
  rw [PointCon.conF, PointCon.conF, FloorLevels.restr_lvl]
  change 𝒦.L p.1 (ξ (𝒰.val i ((𝒦.restr hϖ i).pt p)) - (𝓁.lvl ξ (𝓁.fl (𝒰.val i ((𝒦.restr hϖ i).pt p))), 0)) = _
  rw [𝒦.restr_pt hϖ i p]

end Levels

/-! ## 4. The operator -/

/-- **The values of the operator on `{e = 0, ℓ = 0}`.** -/
theorem floorSplit_op_apply {X : NodedSurface} {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] (ho : HasOrbitEnds W J a u) (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] {Z : Set X.S} (𝒱 : DomainVar X.j Z V) {K : Type} [Fintype K] [DecidableEq K] {𝓁 : FloorLevels W K} {P : Type} [Fintype P] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)]
    (𝒦 : PointCon 𝓁 ι P N) (hW : W.pts ⊆ Z) {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁)
    (x : LinearMap.ker (cutLevel c (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] K → ℝ)) :
    (floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).op.1 x = plusOp (varCol 𝒜 h ho D₀ hℓ m 𝒱 hW) (floorMapOp 𝒜 h ho D₀ hℓ m) (c.incl (x : X₁)) := by
  change (c.op _ _).1 ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).incl x) = _
  have e : (floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).incl x = (x : X₁) :=
    (congrArg (· + (x : X₁)) (map_zero (cutShift c (floorShiftMap 𝒜 h D₀ hℓ m 𝓁)))).trans (zero_add _)
  rw [e]; rfl

section Pair

variable (𝒰 : W.Partition Bool) [∀ i, Fintype (𝒰.sys i).Γ] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] {V' : Bool → Type} [∀ i, NormedAddCommGroup (V' i)] [∀ i, NormedSpace ℝ (V' i)] [∀ i, FiniteDimensional ℝ (V' i)] [∀ i, CompleteSpace (V' i)]
  {Z : Set X.S} (p : ∀ i, (𝒰.surf i).S) (𝒱 : DomainVar X.j Z V) (κ : (∀ i, V' i) ≃L[ℝ] V) (hκ : ∀ v i (y : (𝒰.surf i).S), (𝒱.A (κ v)).val (𝒰.val i y) = (𝒱.A (κ (Pi.single i (v i)))).val (𝒰.val i y)) (hW : W.pts ⊆ Z)
  {K : Type} [Fintype K] {ϖ : K → Bool} {P : Type} [Fintype P] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] {𝓁 : FloorLevels W K} (𝒦 : PointCon 𝓁 ι P N) (hϖ : ∀ x i, x ∈ 𝒰.U i ↔ ϖ (𝓁.fl x) = i)

include hW in
theorem pts_part (i : Bool) : (𝒰.sys i).pts ⊆ 𝒰.val i ⁻¹' Z := fun _ hy => hW ((pts_restr (𝒰.sat i)).1 hy)

/-- **The variables**: a variation, constants and a section on each of the two parts. The part `true` stands first. -/
def pairS (κ : (∀ i, V' i) ≃L[ℝ] V) : ((V' true × Dom ((𝒰.sys true).Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 (𝒰.restr_map h true)) hℓ) × (V' false × Dom ((𝒰.sys false).Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 (𝒰.restr_map h false)) hℓ)) ≃L[ℝ] (V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) :=
  (ContinuousLinearEquiv.prodProdProdComm ℝ _ _ _ _).trans (((boolE V').trans κ).prodCongr ((boolE fun i => Dom ((𝒰.sys i).Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 (𝒰.restr_map h i)) hℓ).trans (domS 𝒰 𝒜 h ho D₀ hℓ m)))

/-- The part `i` of the variables. -/
def pairAt (w : ((V' true × Dom ((𝒰.sys true).Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 (𝒰.restr_map h true)) hℓ) × (V' false × Dom ((𝒰.sys false).Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 (𝒰.restr_map h false)) hℓ))) : ∀ i, V' i × Dom ((𝒰.sys i).Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 (𝒰.restr_map h i)) hℓ
  | true => w.1
  | false => w.2

theorem pairS_fst (w) : (pairS 𝒜 h ho D₀ hℓ m 𝒰 κ w).1 = κ fun i => (pairAt 𝒜 h hℓ m 𝒰 w i).1 := congrArg κ (funext fun i => by cases i <;> rfl)

theorem pairS_apply (w) (i : Bool) {y : (𝒰.surf i).S} (hy : y ∉ (𝒰.sys i).pts) :
    fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (𝒰.val i y) (pairS 𝒜 h ho D₀ hℓ m 𝒰 κ w).2 = fullEv m (isMatched_mapBundle 𝒜 (𝒰.restr_map h i)) ((𝒰.choice D₀ i).fields 𝒜 (𝒰.restr_map h i)) hℓ y (pairAt 𝒜 h hℓ m 𝒰 w i).2 :=
  (domS_apply 𝒰 𝒜 h ho D₀ hℓ m _ i hy).trans (by cases i <;> rfl)

/-- **The levels of a pair.** -/
theorem lev_pairS (w) (i : Bool) (k : {k // ϖ k = i}) : 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (pairS 𝒜 h ho D₀ hℓ m 𝒰 κ w).2 k.1 =
    (𝓁.restr hϖ i).lev m (isMatched_mapBundle 𝒜 (𝒰.restr_map h i)) ((𝒰.choice D₀ i).fields 𝒜 (𝒰.restr_map h i)) hℓ (pairAt 𝒜 h hℓ m 𝒰 w i).2 k := by
  rw [FloorLevels.lev_apply, FloorLevels.lev_apply, ← 𝓁.restr_lvl hϖ]
  exact (𝓁.restr hϖ i).lvl_congr fun y hy => pairS_apply 𝒜 h ho D₀ hℓ m 𝒰 κ w i ((𝓁.restr hϖ i).off k y hy)

/-- **The constraints of a pair.** -/
theorem con_pairS (w) (i : Bool) (q : {p // ϖ (𝓁.fl (𝒦.pt p)) = i}) : 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (pairS 𝒜 h ho D₀ hℓ m 𝒰 κ w).2 q.1 =
    (𝒦.restr hϖ i).con m (isMatched_mapBundle 𝒜 (𝒰.restr_map h i)) ((𝒰.choice D₀ i).fields 𝒜 (𝒰.restr_map h i)) hℓ (pairAt 𝒜 h hℓ m 𝒰 w i).2 q := by
  rw [PointCon.con_apply, PointCon.con_apply, ← pairS_apply 𝒜 h ho D₀ hℓ m 𝒰 κ w i ((𝒦.restr hϖ i).off q), ← lev_pairS 𝒜 h ho D₀ hℓ m 𝒰 κ hϖ w i, 𝒦.restr_pt hϖ i q]
  change _ = 𝒦.L q.1 (_ - (𝓁.lev m _ _ hℓ _ (𝓁.fl (𝒰.val i ((𝒦.restr hϖ i).pt q))), 0))
  rw [𝒦.restr_pt hϖ i q]

/-- **The operator of a pair.** -/
theorem op_pairS (w) : (isSplit_map 𝒜 h 𝒰).formU hℓ m (plusOp (varCol 𝒜 (𝒰.restr_map h true) (𝒰.restr_ends ho true) (𝒰.choice D₀ true) hℓ m (DomainVar.restr 𝒰 p 𝒱 κ hκ true) (pts_part 𝒰 hW true)) (floorMapOp 𝒜 (𝒰.restr_map h true) (𝒰.restr_ends ho true) (𝒰.choice D₀ true) hℓ m) w.1, plusOp (varCol 𝒜 (𝒰.restr_map h false) (𝒰.restr_ends ho false) (𝒰.choice D₀ false) hℓ m (DomainVar.restr 𝒰 p 𝒱 κ hκ false) (pts_part 𝒰 hW false)) (floorMapOp 𝒜 (𝒰.restr_map h false) (𝒰.restr_ends ho false) (𝒰.choice D₀ false) hℓ m) w.2) =
    plusOp (varCol 𝒜 h ho D₀ hℓ m 𝒱 hW) (floorMapOp 𝒜 h ho D₀ hℓ m) (pairS 𝒜 h ho D₀ hℓ m 𝒰 κ w) := (mapBundle 𝒜 h).ev_inj fun y => by
  obtain ⟨i, y, rfl⟩ := 𝒰.exists_val y
  have e1 : (mapBundle 𝒜 h).ev hℓ m (𝒰.val i y) ((isSplit_map 𝒜 h 𝒰).formU hℓ m (plusOp (varCol 𝒜 (𝒰.restr_map h true) (𝒰.restr_ends ho true) (𝒰.choice D₀ true) hℓ m (DomainVar.restr 𝒰 p 𝒱 κ hκ true) (pts_part 𝒰 hW true)) (floorMapOp 𝒜 (𝒰.restr_map h true) (𝒰.restr_ends ho true) (𝒰.choice D₀ true) hℓ m) w.1, plusOp (varCol 𝒜 (𝒰.restr_map h false) (𝒰.restr_ends ho false) (𝒰.choice D₀ false) hℓ m (DomainVar.restr 𝒰 p 𝒱 κ hκ false) (pts_part 𝒰 hW false)) (floorMapOp 𝒜 (𝒰.restr_map h false) (𝒰.restr_ends ho false) (𝒰.choice D₀ false) hℓ m) w.2)) =
      (mapBundle 𝒜 (𝒰.restr_map h i)).ev hℓ m y (plusOp (varCol 𝒜 (𝒰.restr_map h i) (𝒰.restr_ends ho i) (𝒰.choice D₀ i) hℓ m (DomainVar.restr 𝒰 p 𝒱 κ hκ i) (pts_part 𝒰 hW i)) (floorMapOp 𝒜 (𝒰.restr_map h i) (𝒰.restr_ends ho i) (𝒰.choice D₀ i) hℓ m) (pairAt 𝒜 h hℓ m 𝒰 w i)) :=
    ((isSplit_map 𝒜 h 𝒰).formS_apply hℓ _ i y).trans (by cases i <;> rfl)
  refine e1.trans ?_
  refine (plusOp_varCol 𝒜 (𝒰.restr_map h i) (𝒰.restr_ends ho i) (𝒰.choice D₀ i) hℓ m (DomainVar.restr 𝒰 p 𝒱 κ hκ i) (pts_part 𝒰 hW i) _ _ _ y).trans (Eq.symm ((plusOp_varCol 𝒜 h ho D₀ hℓ m 𝒱 hW _ _ _ (𝒰.val i y)).trans ?_))
  have sp := isSplit_map 𝒜 h 𝒰
  refine congrArg₂ (· + ·) ?_ ?_
  · refine (𝒰.cr_restr sp.P sp.K sp.A i y fun hy => ?_).symm.trans ?_
    · exact (mdiff_of_maps (by omega) (sev_mem (isMatched_mapBundle 𝒜 h) _).1 hy).add (((D₀.fields 𝒜 h).smooth _ _ hy).mdifferentiableAt (by simp))
    · exact congrFun (cr_congr_off fun z hz => pairS_apply 𝒜 h ho D₀ hℓ m 𝒰 κ w i hz) y
  · by_cases hy : y ∈ (𝒰.sys i).pts
    · rw [varForm_zero 𝒜 a u ((𝒱.off _ _ (hW ((pts_restr (𝒰.sat i)).1 hy))).self_of_nhds), varForm_zero 𝒜 _ _ (((DomainVar.restr 𝒰 p 𝒱 κ hκ i).off _ _ (pts_part 𝒰 hW i hy)).self_of_nhds)]
    · exact varForm_part 𝒰 𝒜 h ((congrArg (fun v => (𝒱.A v).val (𝒰.val i y)) (pairS_fst 𝒜 h ho D₀ hℓ m 𝒰 κ w)).trans (DomainVar.restr_val 𝒰 p 𝒱 κ hκ _ i y).symm) hy

/-- **The operator of two floors with variations, constraints and levels** is the pair of the operators of the floors; the part `true` stands first. -/
theorem cutPair_floors : CutPair (𝒦.conV 𝒜 h D₀ hℓ m V) (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) (plusOp (varCol 𝒜 h ho D₀ hℓ m 𝒱 hW) (floorMapOp 𝒜 h ho D₀ hℓ m))
    ((𝒦.restr hϖ true).conV 𝒜 (𝒰.restr_map h true) (𝒰.choice D₀ true) hℓ m (V' true)) ((𝓁.restr hϖ true).lev m (isMatched_mapBundle 𝒜 (𝒰.restr_map h true)) ((𝒰.choice D₀ true).fields 𝒜 (𝒰.restr_map h true)) hℓ) (plusOp (varCol 𝒜 (𝒰.restr_map h true) (𝒰.restr_ends ho true) (𝒰.choice D₀ true) hℓ m (DomainVar.restr 𝒰 p 𝒱 κ hκ true) (pts_part 𝒰 hW true)) (floorMapOp 𝒜 (𝒰.restr_map h true) (𝒰.restr_ends ho true) (𝒰.choice D₀ true) hℓ m))
    ((𝒦.restr hϖ false).conV 𝒜 (𝒰.restr_map h false) (𝒰.choice D₀ false) hℓ m (V' false)) ((𝓁.restr hϖ false).lev m (isMatched_mapBundle 𝒜 (𝒰.restr_map h false)) ((𝒰.choice D₀ false).fields 𝒜 (𝒰.restr_map h false)) hℓ) (plusOp (varCol 𝒜 (𝒰.restr_map h false) (𝒰.restr_ends ho false) (𝒰.choice D₀ false) hℓ m (DomainVar.restr 𝒰 p 𝒱 κ hκ false) (pts_part 𝒰 hW false)) (floorMapOp 𝒜 (𝒰.restr_map h false) (𝒰.restr_ends ho false) (𝒰.choice D₀ false) hℓ m))
    (pairS 𝒜 h ho D₀ hℓ m 𝒰 κ) ((isSplit_map 𝒜 h 𝒰).formU hℓ m).symm where
  con w := by
    constructor
    · intro e
      exact ⟨funext fun q => (con_pairS 𝒜 h ho D₀ hℓ m 𝒰 κ 𝒦 hϖ w true q).symm.trans (congrFun e q.1), funext fun q => (con_pairS 𝒜 h ho D₀ hℓ m 𝒰 κ 𝒦 hϖ w false q).symm.trans (congrFun e q.1)⟩
    · rintro ⟨e1, e2⟩
      refine funext fun q => ?_
      cases hq : ϖ (𝓁.fl (𝒦.pt q))
      · exact (con_pairS 𝒜 h ho D₀ hℓ m 𝒰 κ 𝒦 hϖ w false ⟨q, hq⟩).trans (congrFun e2 ⟨q, hq⟩)
      · exact (con_pairS 𝒜 h ho D₀ hℓ m 𝒰 κ 𝒦 hϖ w true ⟨q, hq⟩).trans (congrFun e1 ⟨q, hq⟩)
  lev w _ := by
    constructor
    · intro e
      exact ⟨funext fun q => (lev_pairS 𝒜 h ho D₀ hℓ m 𝒰 κ hϖ w true q).symm.trans (congrFun e q.1), funext fun q => (lev_pairS 𝒜 h ho D₀ hℓ m 𝒰 κ hϖ w false q).symm.trans (congrFun e q.1)⟩
    · rintro ⟨e1, e2⟩
      refine funext fun q => ?_
      cases hq : ϖ q
      · exact (lev_pairS 𝒜 h ho D₀ hℓ m 𝒰 κ hϖ w false ⟨q, hq⟩).trans (congrFun e2 ⟨q, hq⟩)
      · exact (lev_pairS 𝒜 h ho D₀ hℓ m 𝒰 κ hϖ w true ⟨q, hq⟩).trans (congrFun e1 ⟨q, hq⟩)
  op w := (ContinuousLinearEquiv.symm_apply_eq _).2 (op_pairS 𝒜 h ho D₀ hℓ m 𝒰 p 𝒱 κ hκ hW w).symm

variable {X₀ X₁ X₂ : Type} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
  [∀ p, FiniteDimensional ℝ (N p)] [DecidableEq K]

/-- **The operator on `{e = 0, ℓ = 0}` of two floors** is the direct sum of the operators of the floors. -/
theorem near_floors (c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₀) (c₂ : ConstraintCut ((𝒦.restr hϖ true).conV 𝒜 (𝒰.restr_map h true) (𝒰.choice D₀ true) hℓ m (V' true)) X₂) (c₁ : ConstraintCut ((𝒦.restr hϖ false).conV 𝒜 (𝒰.restr_map h false) (𝒰.choice D₀ false) hℓ m (V' false)) X₁) :
    Orientation.Near ((cutPair_floors 𝒜 h ho D₀ hℓ m 𝒰 p 𝒱 κ hκ hW 𝒦 hϖ).iso c c₂ c₁) ((isSplit_map 𝒜 h 𝒰).formU hℓ m).symm (floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).op
      (Orientation.prodOp (floorSplit 𝒜 (𝒰.restr_map h true) (𝒰.restr_ends ho true) (𝒰.choice D₀ true) hℓ m (DomainVar.restr 𝒰 p 𝒱 κ hκ true) (𝒦.restr hϖ true) (pts_part 𝒰 hW true) c₂).op (floorSplit 𝒜 (𝒰.restr_map h false) (𝒰.restr_ends ho false) (𝒰.choice D₀ false) hℓ m (DomainVar.restr 𝒰 p 𝒱 κ hκ false) (𝒦.restr hϖ false) (pts_part 𝒰 hW false) c₁).op) :=
  (cutPair_floors 𝒜 h ho D₀ hℓ m 𝒰 p 𝒱 κ hκ hW 𝒦 hϖ).near c c₂ c₁ (floorSplit_op_apply 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c) (floorSplit_op_apply 𝒜 _ _ _ hℓ m _ _ _ c₂) (floorSplit_op_apply 𝒜 _ _ _ hℓ m _ _ _ c₁)

end Pair

end SFT
