import SFT.Building.CylinderDegree
import SFT.Building.BuildingWitness

/-!
# Maps of a cylinder into a periodic orbit

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §3.1, the definition of a trivial cylinder.

* **`NodedSurface.exists_cylinder`**: on a sphere without two points `z`, `z'` there are coordinates `(r, t) ∈ (-1, 1) × S¹`, which are
  positive polar coordinates of holomorphic charts at `z` and at `z'`.
* **`exists_loopHomotopy`**: a map of `[-1, 1] × S¹` into the image of an embedded loop `γ`, which is `γ(kt + θ)` at `r = 1` and `γ(kt + θ')` at
  `r = -1`, is homotopic to `γ(kt)` through maps of this type.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

/-! ## 1. Coordinates on a sphere without two points -/

theorem inv_cylMap (s : ℝ) (t : S¹) : (cylMap (s, t))⁻¹ = cylMap (-s, -t) := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
  change (cylMap (s, (t : S¹)))⁻¹ = cylMap (-s, -(t : S¹))
  rw [← AddCircle.coe_neg, cylMap_coe, cylMap_coe, expPolar, expPolar, ← Complex.exp_neg]
  congr 1; push_cast; ring

namespace NodedSurface

variable {X : NodedSurface} {x z z' : X.S}

/-- The coordinates `w` and `1/w` of a sphere, centred at two given points. -/
theorem exists_two_charts (hs : SimplyConnectedSpace (connectedComponent x)) (hz : z ∈ connectedComponent x)
    (hz' : z' ∈ connectedComponent x) (hne : z ≠ z') : ∃ φ φ' : OpenPartialHomeomorph X.S ℂ, X.IsHolChart φ z ∧ X.IsHolChart φ' z' ∧
      φ.target = univ ∧ φ'.target = univ ∧ φ.source = connectedComponent x \ {z'} ∧ ∀ w, w ≠ 0 → φ.symm w = φ'.symm w⁻¹ := by
  have : Nonempty X.S := ⟨x⟩
  obtain ⟨g₀, hg₀⟩ := exists_spherePar (X := X.conn) (p := x) hs
  obtain ⟨g, hg, hg1, hg2⟩ := exists_spherePar_two hg₀ hne hz hz'
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := exists_sphereChart hg holChart_etaS
  obtain ⟨φ', h1', h2', h3', h4', h5'⟩ := exists_sphereChart hg holChart_zetaS
  have hzφ : z ∈ φ.source := by rw [h3, ← hg1]; exact ⟨_, inftyS_mem_etaS, rfl⟩
  have hz0 : φ z = 0 := by rw [← hg1, h5 _ inftyS_mem_etaS, etaS_inftyS]
  have hzφ' : z' ∈ φ'.source := by rw [h3', ← hg2]; exact ⟨_, zeroS_mem_zetaS, rfl⟩
  have hz0' : φ' z' = 0 := by rw [← hg2, h5' _ zeroS_mem_zetaS, zetaS_zeroS]
  refine ⟨φ, φ', h1.isHolChart hzφ hz0, h1'.isHolChart hzφ' hz0', h2, h2', ?_, fun w hw => ?_⟩
  · have hr : (range g : Set X.S) = connectedComponent x := hg.range_eq
    rw [← hr, ← hg2]
    refine h3.trans ?_
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨mem_range_self s, fun h => mem_etaS_source.1 hs (hg.inj h)⟩
    · rintro ⟨⟨s, rfl⟩, h⟩
      exact ⟨s, mem_etaS_source.2 fun hs => h (congrArg g hs), rfl⟩
  · exact (h4 w).trans ((congrArg g (eta_symm hw)).trans (h4' _).symm)

/-- **Cylindrical coordinates on a sphere without two points.** -/
theorem exists_cylinder (hs : SimplyConnectedSpace (connectedComponent x)) (hz : z ∈ connectedComponent x)
    (hz' : z' ∈ connectedComponent x) (hne : z ≠ z') : ∃ (φ φ' : OpenPartialHomeomorph X.S ℂ) (ι : Ioo (-1 : ℝ) 1 → ℝ)
      (g : (Ioo (-1 : ℝ) 1 × S¹) ≃ₜ ↥(connectedComponent x \ {z, z'})), X.IsHolChart φ z ∧ X.IsHolChart φ' z' ∧
      (∀ p, (g p : X.S) = φ.symm (cylMap (ι p.1, p.2))) ∧ (∀ p, (g p : X.S) = φ'.symm (cylMap (-ι p.1, -p.2))) ∧
      Tendsto ι (comap Subtype.val (𝓝[<] 1)) atTop ∧ Tendsto ι (comap Subtype.val (𝓝[>] (-1))) atBot ∧
      Tendsto (fun p => (g p : X.S)) (comap (fun p => (p.1 : ℝ)) (𝓝[<] 1)) (𝓝 z) ∧
      Tendsto (fun p => (g p : X.S)) (comap (fun p => (p.1 : ℝ)) (𝓝[>] (-1))) (𝓝 z') := by
  obtain ⟨φ, φ', h1, h1', h2, h2', h3, h4⟩ := exists_two_charts hs hz hz' hne
  obtain ⟨ι⟩ : Nonempty (Ioo (-1 : ℝ) 1 ≃o ℝ) := ⟨(orderIsoIooNegOneOne ℝ).symm⟩
  have htop : Tendsto ι (comap Subtype.val (𝓝[<] 1)) atTop := by
    refine tendsto_atTop.2 fun M => ?_
    have h1 : Ioo ((ι.symm M : Ioo (-1 : ℝ) 1) : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (ι.symm M).2.2
    filter_upwards [preimage_mem_comap h1] with q hq
    exact ι.symm_apply_le.1 (le_of_lt hq.1)
  have hbot : Tendsto ι (comap Subtype.val (𝓝[>] (-1))) atBot := by
    refine tendsto_atBot.2 fun M => ?_
    have h1 : Ioo (-1 : ℝ) ((ι.symm M : Ioo (-1 : ℝ) 1) : ℝ) ∈ 𝓝[>] (-1 : ℝ) := Ioo_mem_nhdsGT (ι.symm M).2.1
    filter_upwards [preimage_mem_comap h1] with q hq
    exact ι.le_symm_apply.1 (le_of_lt hq.2)
  have hsrc : ∀ w : ℂ, φ.symm w ∈ φ.source := fun w => φ.map_target (h2 ▸ mem_univ _)
  let e : {w : ℂ // w ≠ 0} ≃ₜ ↥(connectedComponent x \ {z, z'}) :=
    { toFun := fun w => ⟨φ.symm w.1, by
        have h5 := hsrc w.1
        rw [h3] at h5
        refine ⟨h5.1, ?_⟩
        rintro (h6 | h6)
        · refine w.2 ?_
          rw [← φ.right_inv (h2 ▸ mem_univ w.1 : w.1 ∈ φ.target), h6]; exact h1.2.1
        · exact h5.2 h6⟩
      invFun := fun y => ⟨φ y.1, fun h0 => y.2.2 (Or.inl (φ.injOn (h3 ▸ ⟨y.2.1, fun h => y.2.2 (Or.inr h)⟩) h1.1 (h0.trans h1.2.1.symm)))⟩
      left_inv := fun w => Subtype.ext (φ.right_inv (h2 ▸ mem_univ _))
      right_inv := fun y => Subtype.ext (φ.left_inv (h3 ▸ ⟨y.2.1, fun h => y.2.2 (Or.inr h)⟩))
      continuous_toFun := by
        have h5 : Continuous fun w : {w : ℂ // w ≠ 0} => φ.symm w.1 :=
          φ.continuousOn_symm.comp_continuous continuous_subtype_val fun w => h2 ▸ mem_univ _
        exact h5.subtype_mk _
      continuous_invFun := by
        have h5 : Continuous fun y : ↥(connectedComponent x \ {z, z'}) => φ y.1 :=
          φ.continuousOn.comp_continuous continuous_subtype_val fun y => h3 ▸ ⟨y.2.1, fun h => y.2.2 (Or.inr h)⟩
        exact h5.subtype_mk _ }
  have hg' : ∀ p : Ioo (-1 : ℝ) 1 × S¹, φ.symm (cylMap (ι p.1, p.2)) = φ'.symm (cylMap (-ι p.1, -p.2)) := fun p => by
    rw [h4 _ (cylMap_ne_zero _), inv_cylMap]
  have hz0 : Tendsto φ.symm (𝓝 0) (𝓝 z) := by
    have h5 := (φ.continuousAt_symm (h2 ▸ mem_univ (0 : ℂ))).tendsto
    rwa [← h1.2.1, φ.left_inv h1.1, h1.2.1] at h5
  have hz0' : Tendsto φ'.symm (𝓝 0) (𝓝 z') := by
    have h5 := (φ'.continuousAt_symm (h2' ▸ mem_univ (0 : ℂ))).tendsto
    rwa [← h1'.2.1, φ'.left_inv h1'.1, h1'.2.1] at h5
  have hc : ∀ l : Filter ℝ, Tendsto (fun p : Ioo (-1 : ℝ) 1 × S¹ => p.1) (comap (fun p => (p.1 : ℝ)) l) (comap Subtype.val l) := fun l => by
    rw [show (fun p : Ioo (-1 : ℝ) 1 × S¹ => (p.1 : ℝ)) = Subtype.val ∘ fun p : Ioo (-1 : ℝ) 1 × S¹ => p.1 from rfl, ← comap_comap]
    exact tendsto_comap
  refine ⟨φ, φ', ι, (ι.toHomeomorph.prodCongr (Homeomorph.refl S¹)).trans (cylHomeo.trans e), h1, h1', fun p => rfl, hg', htop, hbot, ?_, ?_⟩
  · exact hz0.comp (tendsto_cylMap_top (f := fun q : Ioo (-1 : ℝ) 1 × S¹ => (ι q.1, q.2)) (htop.comp (hc _)))
  · refine Tendsto.congr (fun p => (hg' p).symm) (hz0'.comp (tendsto_cylMap_top (f := fun q : Ioo (-1 : ℝ) 1 × S¹ => (-ι q.1, -q.2)) ?_))
    exact tendsto_neg_atBot_atTop.comp (hbot.comp (hc _))

end NodedSurface

/-! ## 2. Maps into an embedded loop -/

/-- A continuous map `[-1, 1] × S¹ → S¹` of degree `0` on the circles has a continuous real lift. -/
theorem exists_lift_cylinder {f : ℝ × S¹ → S¹} (hf : ContinuousOn f (Icc (-1) 1 ×ˢ univ)) {θ : S¹} (h1 : ∀ t, f (1, t) = θ) :
    ∃ F : ℝ × S¹ → ℝ, Continuous F ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t, (F (s, t) : S¹) = f (s, t) := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  let c : ℝ → ℝ := fun s => projIcc (-1 : ℝ) 1 hle s
  have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hc1 : ∀ s, c s ∈ Icc (-1 : ℝ) 1 := fun s => (projIcc (-1 : ℝ) 1 hle s).2
  have hc2 : ∀ s ∈ Icc (-1 : ℝ) 1, c s = s := fun s hs => congrArg Subtype.val (projIcc_of_mem hle hs)
  let f' : C(ℝ × ℝ, S¹) := ⟨fun p => f (c p.1, (p.2 : S¹)), hf.comp_continuous
    ((hc.comp continuous_fst).prodMk (continuous_coeCircle.comp continuous_snd)) fun p => ⟨hc1 _, mem_univ _⟩⟩
  obtain ⟨u, hu⟩ := surjective_coeCircle (f' (0, 0))
  obtain ⟨L, ⟨-, hL⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts f' (0, 0) u hu
  have hL' : ∀ s t : ℝ, (L (s, t) : S¹) = f (c s, (t : S¹)) := fun s t => congrFun hL (s, t)
  obtain ⟨n, hn⟩ := exists_int_of_coe_eq (X := ℝ × ℝ) (f := fun p => L (p.1, p.2 + 1)) (g := L) (by fun_prop) L.continuous fun p => by
    rw [hL', hL', coeCircle_add_one]
  -- the integer is `0`, as the lift is constant for `s = 1`
  have hn0 : (n : ℝ) = 0 := by
    obtain ⟨u₁, hu₁⟩ := surjective_coeCircle θ
    obtain ⟨m, hm⟩ := exists_int_of_coe_eq (X := ℝ) (f := fun t => L (1, t)) (g := fun _ => u₁) (by fun_prop) continuous_const fun t => by
      rw [hL', hc2 1 (by norm_num), h1, hu₁]
    have h2 := hn (1, 0)
    simp only [hm] at h2
    linarith
  have hper : ∀ s, Periodic (fun t => L (s, t)) 1 := fun s t => by
    have := hn (s, t); rw [hn0, add_zero] at this; exact this
  refine ⟨fun p => (hper p.1).lift p.2, ?_, fun s hs t => ?_⟩
  · have hq : IsOpenQuotientMap (Prod.map id ((↑) : ℝ → S¹) : ℝ × ℝ → ℝ × S¹) :=
      IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
    refine hq.isQuotientMap.continuous_iff.2 (L.continuous.congr fun p => ?_)
    exact ((hper p.1).lift_coe p.2).symm
  · obtain ⟨t, rfl⟩ := surjective_coeCircle t
    have h3 : (hper s).lift (t : S¹) = L (s, t) := (hper s).lift_coe t
    exact (congrArg ((↑) : ℝ → S¹) h3).trans (by rw [hL', hc2 s hs])

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [T2Space Q]

/-- **Maps of a cylinder into an embedded loop** with standard ends are homotopic to `γ(kt)` through maps with standard ends. -/
theorem exists_loopHomotopy (γ : EmbeddedLoop E Q) (k : ℕ) {w : ℝ × S¹ → Q} (hw : ContinuousOn w (Icc (-1) 1 ×ˢ univ))
    (hγ : ∀ p ∈ (Icc (-1) 1 ×ˢ univ : Set (ℝ × S¹)), w p ∈ range γ.1) {θ θ' : S¹} (h1 : ∀ t, w (1, t) = γ.1 (k • t + θ))
    (h2 : ∀ t, w (-1, t) = γ.1 (k • t + θ')) :
    ∃ (h : ℝ × ℝ × S¹ → Q) (η η' : ℝ → S¹), ContinuousOn h (univ ×ˢ Icc (-1) 1 ×ˢ univ) ∧
      (∀ p ∈ (Icc (-1) 1 ×ˢ univ : Set (ℝ × S¹)), h (0, p) = w p) ∧ (∀ p, h (1, p) = γ.1 (k • p.2)) ∧
      ∀ τ t, h (τ, 1, t) = γ.1 (k • t + η τ) ∧ h (τ, -1, t) = γ.1 (k • t + η' τ) := by
  have hγe : IsEmbedding γ.1 := (γ.2.continuous.isClosedEmbedding γ.2.inj).isEmbedding
  let G : ↥(range γ.1) → S¹ := hγe.toHomeomorph.symm
  have hG : ∀ q : ↥(range γ.1), γ.1 (G q) = q.1 := fun q => congrArg Subtype.val (hγe.toHomeomorph.apply_symm_apply q)
  have hGc : Continuous G := hγe.toHomeomorph.symm.continuous
  classical
  let v : ℝ × S¹ → S¹ := fun p => if hp : p ∈ (Icc (-1) 1 ×ˢ univ : Set (ℝ × S¹)) then G ⟨w p, hγ p hp⟩ else 0
  have hv : ∀ p ∈ (Icc (-1) 1 ×ˢ univ : Set (ℝ × S¹)), γ.1 (v p) = w p := fun p hp => by
    simp only [v, dif_pos hp, hG]
  have hvc : ContinuousOn v (Icc (-1) 1 ×ˢ univ) := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have h3 : Continuous fun p : ↥(Icc (-1) 1 ×ˢ univ : Set (ℝ × S¹)) => G ⟨w p.1, hγ p.1 p.2⟩ :=
      hGc.comp ((continuousOn_iff_continuous_domRestrict.1 hw).subtype_mk _)
    exact h3.congr fun p => by simp only [domRestrict_apply, v, dif_pos p.2]
  have hm1 : ∀ t : S¹, ((1 : ℝ), t) ∈ (Icc (-1) 1 ×ˢ univ : Set (ℝ × S¹)) := fun t => ⟨by norm_num, mem_univ _⟩
  have hm2 : ∀ t : S¹, ((-1 : ℝ), t) ∈ (Icc (-1) 1 ×ˢ univ : Set (ℝ × S¹)) := fun t => ⟨by norm_num, mem_univ _⟩
  obtain ⟨F, hF, hF'⟩ := exists_lift_cylinder (f := fun p => v p - k • p.2) (hvc.sub (by fun_prop)) (θ := θ) fun t => by
    have h3 : v (1, t) = k • t + θ := γ.2.inj ((hv _ (hm1 t)).trans (h1 t))
    simp only [h3, add_sub_cancel_left]
  -- the lift is constant at both ends
  have hconst : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ θ₀ : S¹, (∀ t, v (s, t) = k • t + θ₀) → ∀ t, F (s, t) = F (s, 0) := fun s hs θ₀ h3 t => by
    obtain ⟨u₁, hu₁⟩ := surjective_coeCircle θ₀
    obtain ⟨m, hm⟩ := exists_int_of_coe_eq (X := S¹) (f := fun t => F (s, t)) (g := fun _ => u₁) (by fun_prop) continuous_const fun t => by
      rw [hF' s hs, h3, add_sub_cancel_left, hu₁]
    rw [hm t, hm 0]
  have e1 := hconst 1 (by norm_num) θ fun t => γ.2.inj ((hv _ (hm1 t)).trans (h1 t))
  have e2 := hconst (-1) (by norm_num) θ' fun t => γ.2.inj ((hv _ (hm2 t)).trans (h2 t))
  refine ⟨fun p => γ.1 (k • p.2.2 + (((1 - p.1) * F p.2 : ℝ) : S¹)), fun τ => (((1 - τ) * F (1, 0) : ℝ) : S¹),
    fun τ => (((1 - τ) * F (-1, 0) : ℝ) : S¹), Continuous.continuousOn ?_, fun p hp => ?_, fun p => ?_, fun τ t => ⟨?_, ?_⟩⟩
  · refine γ.2.continuous.comp (((continuous_nsmul k).comp (continuous_snd.comp continuous_snd)).add (continuous_coeCircle.comp ?_))
    fun_prop
  · have h3 := hF' p.1 hp.1 p.2
    simp only [sub_zero, one_mul]
    rw [h3, add_sub_cancel, hv p hp]
  · simp
  · simp only [e1 t]
  · simp only [e2 t]

end SFT
