import GWMemoir.P1Zf2
import GWMemoir.P1Mob3
import GWMemoir.P1SmUnif

/-!
# Every object of the charts has arithmetic genus zero and the class `[ℙ¹]`, I

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.4 (p. 4) and
§3.4 (the space `Z_{A,g,m}`), for `Q = S²`, `A = [ℙ¹]`, `g = 0`, `m = 3`.

The objects of the charts are stable maps which need not be holomorphic.  For a small section the
map of the object is near a normal form in the sense of `P1zfNear` (`P1Zf2`), so its domain has
arithmetic genus zero and its class is `[ℙ¹]` (`P1zfNear.genus_class`).  The radii do not depend
on the centres `c`, `κ` nor on the gluing parameters:

* **`p1zf_near_sm`**: every object of the smooth chart (no condition on the section: `ex_q(v)`
  lies in the open hemisphere around `q`);
* **`p1zf_near_N`**: the objects `p1nfObj s h x`, `x = (a, η)`, `‖η‖ < r`;
* **`p1zf_near_T`**: the objects `p1TripObjF h hR x`, `‖η‖ < r`;
* **`p1zf_near_C`**: the objects `p1CObjF hR hβ q τ`, `q = (a₁, a₂, η)`, `‖η‖ < r`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "φe" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

variable {m : ℕ} {δ : ℝ}

/-! ## 1. The three domains -/

/-- The triple `(e₀, e₁, e₂)`. -/
def p1zfE : p1Conf3 := ⟨(pt 0, pt 1, pt 2), fun h => absurd (pt_injective h) (by decide),
  fun h => absurd (pt_injective h) (by decide), fun h => absurd (pt_injective h) (by decide)⟩

/-- The identity as a holomorphic automorphism of `S²`. -/
def p1zfId : HolAutS2 := p1MAutComp (p1MobAut p1zfE) (p1MobAut p1zfE).symm

lemma p1zfId_φ (z : S2) : p1zfId.φ z = z := (p1MobAut p1zfE).left z

/-- **One sphere**: `Φ⁻¹ ∘ u` is in the hemispheres around `B`. -/
theorem p1zf_near_one {α : StableMap omS2 m 3 δ} {w : Fin m → S2} {hw : Injective w}
    {u : S2 → S2} (hd : α.dom = p1nmSph w hw) (hu : HEq α.u u) (Φ B : HolAutS2)
    (h : ∀ z, 0 < inner ℝ ((B.φ z : S2) : E3) ((Φ.ψ (u z) : S2) : E3)) : P1zfNear α := by
  obtain ⟨X, v, h1, h2, h3, h4, h5, h6⟩ := α
  dsimp only at hd
  subst hd
  obtain rfl := eq_of_heq hu
  refine ⟨0, (NodalSurface.Iso.refl (p1nmSph w hw)).φ,
    (NodalSurface.Iso.refl (p1nmSph w hw)).holo, ncard_empty _, fun z z' hz _ => ?_, Φ, B, pt 0,
    fun z => h z, fun v hv => absurd (Subsingleton.elim (α := Fin 1) v 0) hv⟩
  obtain ⟨p, hp, -⟩ := hz
  exact absurd hp (notMem_empty p)

/-- **Two spheres joined at `(e₂, e₂)`**: the first is the main sphere. -/
theorem p1zf_near_two {α : StableMap omS2 m 3 δ} {w : Fin m → S22} {hw : Injective w}
    {hn : ∀ i, ∀ p ∈ twoSpheres.nodes, w i ∉ p}
    {u : S22 → S2} (hd : α.dom = twoSpheres.setMarked w hw hn) (hu : HEq α.u u)
    (Φ B : HolAutS2) (c : S2)
    (h : ∀ z, 0 < inner ℝ ((B.φ z : S2) : E3) ((Φ.ψ (u (Sum.inl z)) : S2) : E3))
    (h' : ∀ z, 0 < inner ℝ (c : E3) ((Φ.ψ (u (Sum.inr z)) : S2) : E3)) : P1zfNear α := by
  obtain ⟨X, v, h1, h2, h3, h4, h5, h6⟩ := α
  dsimp only at hd
  subst hd
  obtain rfl := eq_of_heq hu
  have key : ∀ z : S2, (Sum.inl z : S22) ∈ (twoSpheres.setMarked w hw hn).nodalPts → z = pt 2 := by
    rintro z ⟨p, hp, hz⟩
    have hp' : p = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hp
    rw [hp'] at hz
    rcases Sym2.mem_iff.1 hz with hz | hz
    · exact Sum.inl_injective hz
    · exact absurd hz Sum.inl_ne_inr
  refine ⟨1, (NodalSurface.Iso.refl (twoSpheres.setMarked w hw hn)).φ,
    (NodalSurface.Iso.refl (twoSpheres.setMarked w hw hn)).holo, ncard_singleton _,
    fun z z' hz hz' => (key z hz).trans (key z' hz').symm, Φ, B, c, fun z => h z,
    fun v hv z => ?_⟩
  have hv1 : v = 1 := by revert v; decide
  subst hv1
  exact h' z

/-- **The chain of three spheres**: the component `0` is the main sphere. -/
theorem p1zf_near_chain {α : StableMap omS2 3 3 δ} {τ : Equiv.Perm (Fin 3)}
    {u : NTSph 2 → S2} (hd : α.dom = chain3Dom τ) (hu : HEq α.u u)
    (Φ B : HolAutS2) (c : S2)
    (h : ∀ z, 0 < inner ℝ ((B.φ z : S2) : E3) ((Φ.ψ (u (NTSph.comp 2 0 z)) : S2) : E3))
    (h' : ∀ v, v ≠ 0 → ∀ z, 0 < inner ℝ (c : E3) ((Φ.ψ (u (NTSph.comp 2 v z)) : S2) : E3)) :
    P1zfNear α := by
  obtain ⟨X, v, h1, h2, h3, h4, h5, h6⟩ := α
  dsimp only at hd
  subst hd
  obtain rfl := eq_of_heq hu
  have hN : (chain3Dom τ).nodes.ncard = 2 := by
    change chain3.X.nodes.ncard = 2
    rw [chain3_nodes]
    refine ncard_pair (α := Sym2 (NTSph 2)) fun h => ?_
    have h1 : NTSph.comp 2 0 (pt 2) ∈
        s(NTSph.comp 2 1 (-pt 2), NTSph.comp 2 2 (pt 2)) := by
      rw [← h]; exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.1 h1 with h2 | h2
    · exact absurd (NTSph.comp_inj.1 h2).1 (by decide)
    · exact absurd (NTSph.comp_inj.1 h2).1 (by decide)
  have key : ∀ z : S2, NTSph.comp 2 0 z ∈ (chain3Dom τ).nodalPts → z = pt 2 := by
    rintro z ⟨p, hp, hz⟩
    have hp' : p ∈ chain3.X.nodes := hp
    rw [chain3_nodes] at hp'
    rcases hp' with rfl | rfl <;> rcases Sym2.mem_iff.1 hz with h2 | h2
    · exact (NTSph.comp_inj.1 h2).2
    · exact absurd (NTSph.comp_inj.1 h2).1 (by decide)
    · exact absurd (NTSph.comp_inj.1 h2).1 (by decide)
    · exact absurd (NTSph.comp_inj.1 h2).1 (by decide)
  exact ⟨2, (NodalSurface.Iso.refl (chain3Dom τ)).φ, (NodalSurface.Iso.refl (chain3Dom τ)).holo,
    hN, fun z z' hz hz' => (key z hz).trans (key z' hz').symm, Φ, B, c, h, h'⟩

/-! ## 2. The smooth chart -/

/-- `ex_q(v)` lies in the open hemisphere around `q`, for every `v`. -/
lemma p1zf_ex_inner (q : S2) (v : E2) :
    0 < inner ℝ (q : E3) ((ncM_localAddition.ex ⟨q, v⟩ : S2) : E3) := by
  rw [ncM_localAddition_ex_coe, inner_smul_right, inner_add_right, inner_incD, add_zero,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
  have : (q : E3) + incD q v ≠ 0 := ncM_lift_ne_zero q v
  have := norm_pos_iff.2 this
  positivity

section Sm

variable {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)

/-- **Every object of the smooth chart is near a normal form.** -/
theorem p1zf_near_sm (p : p1Conf3) (ξ : (p1H0 hAs δs h0s hmonos) 0)
    (hξ : ‖ξ‖ < p1SmRad hAs δs h0s hmonos) (d : ℝ) :
    P1zfNear (p1SmStableMap hAs δs h0s hmonos p ξ hξ d) := by
  refine p1zf_near_one (w := pt) (hw := pt_injective) (u := p1SmU hAs δs h0s hmonos p ξ) rfl
    HEq.rfl (p1MobAut p) p1zfId fun z => ?_
  rw [p1zfId_φ]
  have e : (p1MobAut p).ψ (p1SmU hAs δs h0s hmonos p ξ z) =
      p1SmEx (p1H0Sec hAs δs h0s hmonos ξ.1) z := (p1MobAut p).left _
  rw [e]
  exact p1zf_ex_inner z _

end Sm

/-! ## 3. The ghost-bubble charts and the charts at `D₁₂₃` -/

section NT

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono)

/-- The bounds behind `p1zf_near_N` and `p1zf_near_T`. -/
theorem p1zf_NT_bounds : ∃ r > 0, ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r → ∀ c : p1Conf3,
    ((∀ z, 0 < inner ℝ ((p1zfId.φ z : S2) : E3)
        (((p1MobAut c).ψ (p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x) (Sum.inl z)) : S2) : E3)) ∧
      ∀ z, 0 < inner ℝ ((pt 2 : S2) : E3)
        (((p1MobAut c).ψ (p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x) (Sum.inr z)) : S2) : E3)) ∧
    ∀ {β : ℝ → ℝ}, IsCutoff β → ∀ a : ℂ, ∀ (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2), ∀ z,
      0 < inner ℝ (((p1cfMcAut (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha)).symm.φ z : S2) : E3)
        (((p1MobAut c).ψ (p1NMapSa p1NLoc c β a (p1NEta hA δ h0 hmono hD x) z) : S2) : E3) := by
  obtain ⟨r₁, hr₁, H₁⟩ := p1c7_eta_close hA δ h0 hmono hD p1NLoc one_pos
  obtain ⟨r₂, hr₂, H₂⟩ := p1mob3_eta_gl hA δ h0 hmono hD one_pos
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun x hx c => ⟨⟨fun z => ?_, fun z => ?_⟩,
    fun {β} hβ a ha0 ha z => ?_⟩⟩
  · have h := H₁ x (hx.trans_le (min_le_left _ _)) (Sum.inl z)
    rw [p1NFold_inl] at h
    rw [p1zfId_φ]
    refine p1zf_inner_pos ?_
    have e : (p1MobAut c).ψ (p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x) (Sum.inl z)) =
      p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) (Sum.inl z) := (p1MobAut c).left _
    rwa [e]
  · have h := H₁ x (hx.trans_le (min_le_left _ _)) (Sum.inr z)
    rw [p1NFold_inr] at h
    refine p1zf_inner_pos ?_
    have e : (p1MobAut c).ψ (p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x) (Sum.inr z)) =
      p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) (Sum.inr z) := (p1MobAut c).left _
    rwa [e]
  · obtain ⟨h, -⟩ := H₂ hβ a ha0 ha x (hx.trans_le (min_le_right _ _))
    refine p1zf_inner_pos ?_
    have e : (p1MobAut c).ψ (p1NMapSa p1NLoc c β a (p1NEta hA δ h0 hmono hD x) z) =
      p1NGl β a (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x)) (nodeSa_mobInv (nodeSa_c a) z) :=
      (p1MobAut c).left _
    have e2 : (p1cfMcAut (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha)).symm.φ z =
      nodeSa_mobInv (nodeSa_c a) z := p1ngMobInv_apply ha0 ha z
    rw [e, e2]
    exact h _

/-- **The objects of the ghost-bubble charts with small section are near normal forms.** -/
theorem p1zf_near_N : ∃ r > 0, ∀ (s : Fin 3) {c : p1Conf3} {hG : GlueCharts A}
    {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β} {rc : ℝ}
    (h : P1NFRad hA δ h0 hmono hD c rc) (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ rc),
    ‖x.1.2‖ < r → P1zfNear (p1nfObj s h x) := by
  obtain ⟨r, hr, H⟩ := p1zf_NT_bounds hA δ h0 hmono hD
  refine ⟨r, hr, fun s {c hG hσ hδ0 β hβ rc} h x hx => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := H x.1.2 hx c
  by_cases ha0 : x.1.1 = 0
  · obtain ⟨e1, e2⟩ := p1nfObj_zero_dom_u s h x ha0
    exact p1zf_near_two (w := twoSpheres.marked ∘ p1NLab s)
      (hw := twoSpheres.marked.injective.comp (p1NLab s).injective)
      (hn := fun i => twoSpheres.marked_not_nodal (p1NLab s i)) (e1.trans rfl) e2
      (p1MobAut c) p1zfId (pt 2) h1 h2
  · obtain ⟨e1, e2⟩ := p1nst_obj_ne s h x ha0
    exact p1zf_near_one e1 e2 (p1MobAut c) _ (h3 hβ x.1.1 ha0 (p1to_half x))

/-- **The objects of the charts at `D₁₂₃` with small section are near normal forms.** -/
theorem p1zf_near_T : ∃ r > 0, ∀ {c : p1Conf3} {hG : GlueCharts A}
    {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β} {l κ : ℂ}
    (h : P1TripLam l κ) {rc : ℝ} (hR : P1NFRad hA δ h0 hmono hD c rc)
    (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ rc),
    ‖x.1.2‖ < r → P1zfNear (p1TripObjF h hR x) := by
  obtain ⟨r, hr, H⟩ := p1zf_NT_bounds hA δ h0 hmono hD
  refine ⟨r, hr, fun {c hG hσ hδ0 β hβ l κ} h {rc} hR x hx => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := H x.1.2 hx c
  by_cases ha0 : x.1.1 = 0
  · have e1 : (p1TripObjF h hR x).dom = p1TripDom0F l κ h := p1TripObjF_dom_zero h hR x ha0
    have e2 : HEq (p1TripObjF h hR x).u (p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x.1.2)) :=
      (p1TripObj_zero_dom_u h hR x ha0).2
    exact p1zf_near_two (w := p1TripMarked l κ ∘ p1TripLab)
      (hw := (p1TripMarked_adm_lam h).inj.comp p1TripLab.injective)
      (hn := fun i => (p1TripMarked_adm_lam h).not_nodal (p1TripLab i)) (e1.trans rfl) e2
      (p1MobAut c) p1zfId (pt 2) h1 h2
  · have e1 : (p1TripObjF h hR x).dom = _ :=
      (p1TripObjF_dom_ne h hR x ha0).trans (p1TripDomSaF_eq_sph _ _ h)
    have e2 : HEq (p1TripObjF h hR x).u
        (p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2)) :=
      (p1TripObj_ne_dom_u h hR x ha0).2
    exact p1zf_near_one e1 e2 (p1MobAut c) _ (h3 hβ x.1.1 ha0 (p1to_half x))

end NT

/-! ## 4. The corner charts -/

section C

/-- **The objects of the corner charts with small section are near normal forms.** -/
theorem p1zf_near_C (C : NTChart chain3 ntCentre3) : ∃ r > 0, ∀ {κ : p1Conf3} {rc : ℝ}
    (hR : P1coRad C κ rc) {β : ℝ → ℝ} (hβ : IsCutoff β) (q : p1coO C rc)
    (τ : Equiv.Perm (Fin 3)), ‖q.1.2‖ < r → P1zfNear (p1CObjF hR hβ q τ) := by
  obtain ⟨ρ, hρ, ε₁, hε₁, hin, hout⟩ := p1c7_ball_rad one_pos
  have hε : 0 < min ε₁ (1 / 4) := lt_min hε₁ (by norm_num)
  obtain ⟨r₁, hr₁, hcl⟩ := p1c7_corner_close C hε
  obtain ⟨r₂, hr₂, H11⟩ := p1mob3_corner_gl C one_pos
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun {κ rc} hR {β} hβ q τ hx => ?_⟩
  set u := ntExp ntCentre3 C.L (ntocEta C q.1.2) with hu
  have hcl' : ∀ z, dist (u z) (ntCentre3.fold z) < min ε₁ (1 / 4) :=
    hcl q.1.2 (hx.trans_le (min_le_left _ _))
  have hmain : ∀ z, dist (u (NTSph.comp chain3.k 0 z)) z < min ε₁ (1 / 4) := fun z => by
    have h1 := hcl' (NTSph.comp chain3.k 0 z)
    rwa [p1c7_fold_main] at h1
  have hgh : ∀ v : Fin (chain3.k + 1), v ≠ 0 → ∀ z,
      dist (u (NTSph.comp chain3.k v z)) (pt 2) < min ε₁ (1 / 4) := fun v hv z => by
    have h1 := hcl' (NTSph.comp chain3.k v z)
    rwa [ntCentre3.fold_ghost (p1cls_notMem_main hv)] at h1
  have h14 : min ε₁ (1 / 4) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hκ : ∀ y, (p1MobAut κ).ψ (p1Mob κ y) = y := fun y => (p1MobAut κ).left y
  have hF : ∀ {γ : StableMap omS2 5 3 (C.δ 0)}, p1CObj hR hβ q = γ →
      HEq (p1CObjF hR hβ q τ).u γ.u := by rintro _ rfl; rfl
  by_cases h₁ : q.1.1.1 = 0
  · by_cases h₂ : q.1.1.2 = 0
    · refine p1zf_near_chain (p1CObjF_dom_00 hR hβ q τ h₁ h₂) (hF (p1CObj_of_00 hR hβ q h₁ h₂))
        (p1MobAut κ) p1zfId (pt 2) (fun z => ?_) fun v hv z => ?_
      · rw [p1zfId_φ]
        refine p1zf_inner_pos ?_
        have e := hκ (u (NTSph.comp chain3.k 0 z))
        exact (congrArg (dist · z) e).trans_lt ((hmain z).trans h14)
      · refine p1zf_inner_pos ?_
        have e := hκ (u (NTSph.comp chain3.k v z))
        exact (congrArg (dist · (pt 2)) e).trans_lt ((hgh v hv z).trans h14)
    · have hW : ∀ x, p1cgW2 u x ∈ (φe).source ∧ φe (p1cgW2 u x) ∈ ball (φe (pt 2)) ρ := by
        rintro (z | z)
        · exact hin _ ((hgh 1 (by decide) _).trans_le (min_le_left _ _))
        · exact hin _ ((hgh 2 (by decide) _).trans_le (min_le_left _ _))
      refine p1zf_near_two (w := p1cdZ01 (nodeSa_c q.1.1.2) ∘ p1cdLab τ)
        (hw := (p1cdAdm01 (p1cdPar_c h₂ (p1co_half₂ q))).inj.comp (p1cdLab τ).injective)
        (hn := fun i => (p1cdAdm01 (p1cdPar_c h₂ (p1co_half₂ q))).not_nodal (p1cdLab τ i))
        ((p1CObjF_dom_01 hR hβ q τ h₁ h₂).trans rfl) (hF (p1CObj_of_01 hR hβ q h₁ h₂))
        (p1MobAut κ) p1zfId (pt 2) (fun z => ?_) fun z => ?_
      · rw [p1zfId_φ]
        refine p1zf_inner_pos ?_
        have e := hκ (u (NTSph.comp chain3.k 0 z))
        exact (congrArg (dist · z) e).trans_lt ((hmain z).trans h14)
      · refine p1zf_inner_pos ?_
        have e := hκ (p1NGl β q.1.1.2 (p1cgW2 u) (gwIso_R z))
        obtain ⟨h1, h2⟩ := p1c7_gl_ball hβ q.1.1.2 hW (gwIso_R z)
        exact (congrArg (dist · (pt 2)) e).trans_lt (hout _ h1 h2)
  · by_cases h₂ : q.1.1.2 = 0
    · refine p1zf_near_two (w := p1cdZ10 (nodeSa_c q.1.1.1) ∘ p1cdLab τ)
        (hw := (p1cdAdm10 (p1cdPar_c h₁ (p1co_half₁ q))).inj.comp (p1cdLab τ).injective)
        (hn := fun i => (p1cdAdm10 (p1cdPar_c h₁ (p1co_half₁ q))).not_nodal (p1cdLab τ i))
        ((p1CObjF_dom_10 hR hβ q τ h₁ h₂).trans rfl) (hF (p1CObj_of_10 hR hβ q h₁ h₂))
        (p1MobAut κ) (p1c8ScAut q.1.1.1) (pt 2) (fun z => ?_) fun z => ?_
      · refine p1zf_inner_pos ?_
        have e := hκ (p1NGl β q.1.1.1 (p1cgW1 u) (p1cgSc q.1.1.1 z))
        have h := p1mob3_gl_closeF hβ h₁ (p1co_half₁ q) (min_le_right ε₁ (1 / 4)) id (p1cgW1 u)
          p1mob3_id_neck hmain (hgh 1 (by decide)) (p1cgSc q.1.1.1 z)
        refine (congrArg (dist · (p1cgSc q.1.1.1 z)) e).trans_lt (h.trans_le ?_)
        have : min ε₁ (1 / 4) ≤ 1 / 4 := min_le_right _ _
        linarith
      · refine p1zf_inner_pos ?_
        have e := hκ (u (NTSph.comp chain3.k 2 z))
        exact (congrArg (dist · (pt 2)) e).trans_lt ((hgh 2 (by decide) z).trans h14)
    · obtain ⟨e1, e2⟩ := p1cst_obj_ne hR hβ τ q h₁ h₂
      refine p1zf_near_one e1 e2 (p1MobAut κ) (p1c8ScAut q.1.1.1) fun z => p1zf_inner_pos ?_
      obtain ⟨h, -⟩ := H11 hβ q.1.1.1 q.1.1.2 h₁ (p1co_half₁ q) h₂ (p1co_half₂ q) q.1.2
        (hx.trans_le (min_le_right _ _))
      have e := hκ (p1cgGl11 u β q.1.1.1 q.1.1.2 z)
      exact (congrArg (dist · (p1cgSc q.1.1.1 z)) e).trans_lt (h z)

end C

end GWMemoir
