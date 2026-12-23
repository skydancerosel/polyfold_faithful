import GWMemoir.P1Hh7
import GWMemoir.P1Hf7
import GWMemoir.P1Cls4
import GWMemoir.P1CornerUnif

/-!
# The charts at a twisted centre on the chain of three spheres: the slice points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9.  The main
sphere of the chain carries the node `e₂` and no marked point; the slice conditions of the charts
are at `e₀` and `e₁`.  Slice points `q₀`, `q₁` elsewhere are a Möbius reparametrisation of the main
sphere, `μ(e₀, e₁, e₂) = (q₀, q₁, e₂)`; it is an automorphism of the nodal domain, and twists are
carried to twists.

* `p1hhSl A κ`: the twist with `V' = V ∘ (M_κ ⊔ id ⊔ id)` (`p1hhV_sl`), `κ = (q₀, q₁, e₂)`.
* **`p1hh_exists_slice`**: every twisted centre of area `∫ ω` on the main sphere has admissible
  slice points: `dV` is injective at `q₀`, `q₁`, and `V(q₀)`, `V(q₁)`, `V(e₂)` are distinct.
* **`p1hh_ok_of_slice`**: for all such points the conditions `P1hhOK` hold for `p1hhSl A κ` for
  small radii.
* **`p1hh_exists_chart_at`**: every twisted centre of areas `∫ ω`, `0`, `0` is, up to an
  automorphism of the nodal domain, the centre of a chart, for each labelling of the marked points,
  and with arbitrarily small radii; **`p1hh_exists_chart_of_maps`**: the same for the maps of
  `p1hd_twist_chain`, with middle and end maps which need not be constant.
* **`p1hh_exists_ok`**: a witness for all hypotheses.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "𝕊" => p1jcSph jStd

/-! ## 1. The reparametrised twist -/

section Sl

variable (A : P1hdTw chain3.X) (κ : p1Conf3)

/-- The families of the reparametrised twist on the three spheres. -/
def p1hhSlC (v : Fin (chain3.k + 1)) : S2 → p1Conf3 :=
  if v = 0 then p1hdRep (p1hhCmp A 0) κ else fun y => p1hdMul (p1hhCmp A v y) κ

lemma p1hhSlC_zero : p1hhSlC A κ 0 = p1hdRep (p1hhCmp A 0) κ := if_pos rfl

lemma p1hhSlC_ne {v : Fin (chain3.k + 1)} (hv : v ≠ 0) :
    p1hhSlC A κ v = fun y => p1hdMul (p1hhCmp A v y) κ := if_neg hv

lemma p1hhSlC_smooth (v : Fin (chain3.k + 1)) : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ (p1hhSlC A κ v) := by
  by_cases hv : v = 0
  · subst hv
    rw [p1hhSlC_zero]
    exact contMDiff_p1hdRep (p1hhCmp_smooth A 0) κ
  · rw [p1hhSlC_ne A κ hv]
    exact fun y => p1hdMul_smoothAt (p1hhCmp_smooth A v y) contMDiffAt_const

variable {κ} (hκ : p1Pt κ 2 = pt 2)

include hκ in
lemma p1hhSlC_const (j : Fin chain3.k) :
    ∃ c₀, (∀ᶠ y in 𝓝 (ntSignPt (chain3.sgn j)), p1hhSlC A κ (chain3.par j) y = c₀) ∧
      ∀ᶠ y in 𝓝 (pt 2 : S2), p1hhSlC A κ j.succ y = c₀ := by
  obtain ⟨c₀, h⟩ := A.const _ ⟨j, rfl⟩
  have key : ∀ (v : Fin (chain3.k + 1)) (z : S2),
      (∀ᶠ y in 𝓝 (NTSph.comp chain3.k v z : chain3.X.S), A.c y = c₀) →
        ∀ᶠ y in 𝓝 z, p1hhCmp A v y = c₀ := fun v z hz =>
    ((NTSph.contMDiff_comp chain3.k v).continuous.tendsto z).eventually hz
  have h1 := key _ _ (h _ (Sym2.mem_mk_left _ _))
  have h2 := key _ _ (h _ (Sym2.mem_mk_right _ _))
  have hgh : ∀ {v : Fin (chain3.k + 1)} {z : S2}, v ≠ 0 → (∀ᶠ y in 𝓝 z, p1hhCmp A v y = c₀) →
      ∀ᶠ y in 𝓝 z, p1hhSlC A κ v y = p1hdMul c₀ κ := fun {v z} hv hz => by
    rw [p1hhSlC_ne A κ hv]
    exact hz.mono fun y hy => congrArg (fun c => p1hdMul c κ) hy
  refine ⟨p1hdMul c₀ κ, ?_, hgh (Fin.succ_ne_zero j) h2⟩
  change Fin 2 at j
  fin_cases j
  · have e : p1Mob κ (pt 2) = pt 2 := (p1Mob_eval κ 2).trans hκ
    change ∀ᶠ y in 𝓝 (pt 2 : S2), p1hhSlC A κ 0 y = _
    rw [p1hhSlC_zero]
    refine p1hdRep_near ?_
    rw [e]; exact h1
  · exact hgh (by decide) h1

/-- **The twist reparametrised by `M_κ` on the main sphere.** -/
def p1hhSl : P1hdTw chain3.X := p1hdTree chain3 (p1hhSlC A κ) (p1hhSlC_smooth A κ)
  (p1hhSlC_const A hκ)

/-- **The reparametrised centre** is `V ∘ (M_κ ⊔ id ⊔ id)`. -/
theorem p1hhV_sl (y : chain3.X.S) :
    p1hhV (p1hhSl A hκ) y = p1hhV A (p1clsChainD (p1MobAut κ) y) := by
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := chain3.k) y
  have hc : p1hhCmp (p1hhSl A hκ) v z = p1hhSlC A κ v z := p1hdTree_comp chain3 _ _ _ v z
  rw [p1clsChainD_comp]
  by_cases hv : v = 0
  · subst hv
    rw [if_pos rfl, p1hhV_main, p1hhV_main, hc, p1hhSlC_zero]
    exact p1hdRep_apply _ κ z z
  · rw [if_neg hv, p1hhV_ghost _ hv, p1hhV_ghost _ hv, hc, p1hhSlC_ne A κ hv]
    refine (p1Mob_p1hdMul _ κ (pt 2)).trans ?_
    rw [p1Mob_eval, hκ]

lemma p1hhV_sl_main (z : S2) : p1hhV (p1hhSl A hκ) (NTSph.comp chain3.k 0 z) =
    p1hhV A (NTSph.comp chain3.k 0 (p1Mob κ z)) := by
  rw [p1hhV_sl, p1clsChainD_comp, if_pos rfl]; rfl

lemma p1hhV_sl_gh {v : Fin (chain3.k + 1)} (hv : v ≠ 0) (z : S2) :
    p1hhV (p1hhSl A hκ) (NTSph.comp chain3.k v z) = p1hhV A (NTSph.comp chain3.k v z) := by
  rw [p1hhV_sl, p1clsChainD_comp, if_neg hv]

variable {A}

/-- **The areas of the reparametrised centre.** -/
theorem P1hhCls.sl (h : P1hhCls A) : P1hhCls (p1hhSl A hκ) := by
  have e0 : (fun z => p1hhV (p1hhSl A hκ) (NTSph.comp chain3.k 0 z)) =
      fun z => (fun w => p1hhV A (NTSph.comp chain3.k 0 w)) ((p1MobAut κ).φ z) :=
    funext (p1hhV_sl_main A hκ)
  refine ⟨?_, ?_, ?_⟩
  · rw [← p1hh_area_Vv 0 (pt 0), e0, p1hh_area_aut (p1MobAut κ)
      (f := fun w => p1hhV A (NTSph.comp chain3.k 0 w))
      (fun z => (p1hhVv_smooth 0 z).of_le (by simp)) (pt 0) (pt 0)]
    exact (h.val (pt 0)).1
  · rw [← p1hh_area_Vv 1 (pt 0), funext (p1hhV_sl_gh A hκ (v := 1) (by decide))]
    exact (h.val (pt 0)).2.1
  · rw [← p1hh_area_Vv 2 (pt 0), funext (p1hhV_sl_gh A hκ (v := 2) (by decide))]
    exact (h.val (pt 0)).2.2

/-- The differential of the reparametrised centre is injective at `z` if that of `V` is injective
at `M_κ(z)`. -/
lemma p1hh_sl_inj {z q : S2} (hq : p1Mob κ z = q)
    (h : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (fun z : S2 => p1hhV A (NTSph.comp chain3.k 0 z)) q)) :
    Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (fun z : S2 => p1hhV (p1hhSl A hκ) (NTSph.comp chain3.k 0 z)) z) := by
  have e1 : (fun z : S2 => p1hhV (p1hhSl A hκ) (NTSph.comp chain3.k 0 z)) =
      fun z => p1hhV A (NTSph.comp chain3.k 0 ((p1MobAut κ).φ z)) := funext (p1hhV_sl_main A hκ)
  rw [e1]
  subst hq
  have h3 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (fun z : S2 => p1hhV A (NTSph.comp chain3.k 0 z)) ((p1MobAut κ).φ z) :=
    (p1hhVv_smooth 0 _).mdifferentiableAt (by simp)
  have e := mfderiv_comp z h3 (((p1MobAut κ).smooth_φ _).mdifferentiableAt (by simp))
  intro a b hab
  have k1 := congrArg (fun L : E2 →L[ℝ] E2 => L a) e
  have k2 := congrArg (fun L : E2 →L[ℝ] E2 => L b) e
  exact p1hf_mob_dinj _ _ (h ((k1.symm.trans hab).trans k2))

end Sl

/-! ## 2. The admissible slice points -/

/-- **Regular values**: a smooth map of the sphere of area `∫ ω` has, outside any finite set of
values, a value `v(q)` with `dv` injective at `q`. -/
theorem p1hh_exists_reg {v : S2 → S2} (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ v)
    (hA : (𝕊).area omS2 v (pt 0) = p1soA) (F : Finset S2) :
    ∃ q : S2, v q ∉ F ∧ Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) v q) := by
  classical
  have hv1 : ∀ y : S2, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 v y := fun y => (hv y).of_le (by simp)
  obtain ⟨N, hN, hreg⟩ := p1hf_regular_null (X := 𝕊) hv1
  obtain ⟨w, hw, hwO⟩ := p1hf_exists_value (Finset.finite_toSet F).isClosed.isOpen_compl
    (p1pq_exists_notMem F) hN
  have hr := hreg w hw univ
  have hq := p1so_tau_mem w
  have hf := p1hc_fib_finite (X := 𝕊) hv.continuous isClosed_univ hq hr
  have hd := p1hf_area_deg (p1hf_adm (X := 𝕊) hv1) hv.continuous hq hr (F := hf.toFinset)
    (fun z => hf.mem_toFinset.trans ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩) (pt 0)
  rw [hA] at hd
  have hne : hf.toFinset.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty, Int.cast_zero, zero_mul] at hd
    exact p1soA_pos.ne' hd
  obtain ⟨q, hq'⟩ := hne
  have hvq : v q = p1soTau w := (hf.mem_toFinset.1 hq').2
  exact ⟨q, fun h => hwO (by rw [← hvq]; exact h), (hr q (mem_univ _) hvq).2⟩

/-- **Admissible slice points**: `κ = (q₀, q₁, e₂)` with `dV` injective at `q₀`, `q₁` and `V(q₀)`,
`V(q₁)`, `V(e₂)` distinct. -/
structure P1hhSlice (A : P1hdTw chain3.X) (κ : p1Conf3) : Prop where
  node : p1Pt κ 2 = pt 2
  inj : ∀ i : Fin 3, i ≠ 2 → Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
    (fun z : S2 => p1hhV A (NTSph.comp chain3.k 0 z)) (p1Pt κ i))
  val : Injective fun i : Fin 3 => p1hhV A (NTSph.comp chain3.k 0 (p1Pt κ i))

/-- **Every twisted centre of area `∫ ω` on the main sphere has admissible slice points.** -/
theorem p1hh_exists_slice {A : P1hdTw chain3.X} (h : P1hhCls A) : ∃ κ, P1hhSlice A κ := by
  classical
  set v : S2 → S2 := fun z => p1hhV A (NTSph.comp chain3.k 0 z) with hv
  have hvs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ v := p1hhVv_smooth 0
  have hA := (h.val (pt 0)).1
  obtain ⟨q₀, h0, hi0⟩ := p1hh_exists_reg hvs hA {v (pt 2)}
  obtain ⟨q₁, h1, hi1⟩ := p1hh_exists_reg hvs hA {v (pt 2), v q₀}
  rw [Finset.mem_singleton] at h0
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at h1
  refine ⟨⟨(q₀, q₁, pt 2), fun e => h1.2 (congrArg v e).symm, fun e => h0 (congrArg v e),
    fun e => h1.1 (congrArg v e)⟩, rfl, fun i hi => ?_, ?_⟩
  · fin_cases i
    · exact hi0
    · exact hi1
    · exact absurd rfl hi
  · have := p1so_inj3 (a := v q₀) (b := v q₁) (c := v (pt 2)) (fun e => h1.2 e.symm) h0 h1.1
    refine (congrArg Injective (funext fun i => ?_)).mpr this
    fin_cases i <;> rfl

/-! ## 3. Charts at every twisted centre -/

section Chart

variable {C : NTChart chain3 ntCentre3} (hL : C.L = p1NLoc) (hst : P1csgStab C)

include hL hst in
/-- **The radius conditions hold for small radii at all admissible slice points.** -/
theorem p1hh_ok_of_slice {A : P1hdTw chain3.X} (h : P1hhCls A) {κ : p1Conf3}
    (hs : P1hhSlice A κ) (lab : Equiv.Perm (Fin 3)) :
    ∃ (s₁ : ℝ) (r₀ : ℝ) (_ : 0 < r₀), ∀ (r s : ℝ) (hr : 0 < r) (hs' : 0 < s), r ≤ r₀ → s ≤ r₀ →
      P1hhOK C { A := p1hhSl A hs.node, lab := lab, r := r, pos := hr, s := s, spos := hs',
                 s₁ := s₁ } := by
  refine p1hh_ok_small hL hst _ lab (h.sl hs.node)
    (fun i hi => p1hh_sl_inj hs.node (p1Mob_eval κ i) (hs.inj i hi)) ?_
  refine (congrArg Injective (funext fun i => ?_)).mpr hs.val
  rw [p1hhV_sl_main, p1Mob_eval]

include hL hst in
/-- **Every twisted centre of areas `∫ ω`, `0`, `0` is the centre of a chart**, up to an
automorphism of the nodal domain, for each labelling of the marked points, with arbitrarily small
radii. -/
theorem p1hh_exists_chart_at (A : P1hdTw chain3.X) (h : P1hhCls A) (lab : Equiv.Perm (Fin 3))
    {t : ℝ} (ht : 0 < t) :
    ∃ (D : P1hhDat) (f : (chain3Dom lab).Iso (chain3Dom lab)), P1hhOK C D ∧ D.lab = lab ∧
      D.r ≤ t ∧ D.s ≤ t ∧ ∀ y : chain3.X.S, p1hhV D.A y = p1hhV A (f.φ y) := by
  obtain ⟨κ, hs⟩ := p1hh_exists_slice h
  obtain ⟨s₁, r₀, hr₀, H⟩ := p1hh_ok_of_slice hL hst h hs lab
  exact ⟨_, p1clsChainIso lab (p1MobAut κ) ((p1Mob_eval κ 2).trans hs.node),
    H (min r₀ t) (min r₀ t) (lt_min hr₀ ht) (lt_min hr₀ ht) (min_le_left _ _) (min_le_left _ _),
    rfl, min_le_right _ _, min_le_right _ _, p1hhV_sl A hs.node⟩

include hL hst in
/-- **Charts at the maps of `p1hd_twist_chain`**: let `u₀`, `u₁`, `u₂` be smooth maps of the three
spheres of areas `∫ ω`, `0`, `0`, with `u₀ = M_{c₀}` near the node, `u₁` constant near each of its
two nodes and `u₂` constant near its node, and with equal values at the two points of each node.
Then `(u₀, u₁, u₂)` is, up to an automorphism of the nodal domain, the centre of a chart. -/
theorem p1hh_exists_chart_of_maps {u : Fin 3 → S2 → S2}
    (hu : ∀ v, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (u v))
    (hcl : sphere3.area omS2 (u 0) (pt 0) = p1soA) (h1 : sphere3.area omS2 (u 1) (pt 0) = 0)
    (h2 : sphere3.area omS2 (u 2) (pt 0) = 0) {c₀ : p1Conf3}
    (n0 : ∀ᶠ y in 𝓝 (pt 2 : S2), u 0 y = p1Mob c₀ y)
    (n1 : ∀ᶠ y in 𝓝 (pt 2 : S2), u 1 y = p1Mob c₀ (pt 2))
    (n1' : ∀ᶠ y in 𝓝 (-pt 2 : S2), u 1 y = u 1 (-pt 2))
    (n2 : ∀ᶠ y in 𝓝 (pt 2 : S2), u 2 y = u 1 (-pt 2)) (lab : Equiv.Perm (Fin 3)) {t : ℝ}
    (ht : 0 < t) :
    ∃ (D : P1hhDat) (f : (chain3Dom lab).Iso (chain3Dom lab)), P1hhOK C D ∧ D.lab = lab ∧
      D.r ≤ t ∧ D.s ≤ t ∧ ∀ (v : Fin 3) (y z : S2) (w : Fin 3),
        f.φ (NTSph.comp chain3.k v y) = NTSph.comp chain3.k w z →
          p1hhV D.A (NTSph.comp chain3.k v y) = u w z := by
  obtain ⟨A, hA, -⟩ := p1hd_twist_chain hu hcl h1 h2 n0 n1 n1' n2
  have e : ∀ v : Fin (chain3.k + 1), (fun z => p1hhV A (NTSph.comp chain3.k v z)) = u v :=
    fun v => funext (hA v)
  have hc : P1hhCls A := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← p1hh_area_Vv 0 (pt 0), e]; exact hcl
    · rw [← p1hh_area_Vv 1 (pt 0), e]; exact h1
    · rw [← p1hh_area_Vv 2 (pt 0), e]; exact h2
  obtain ⟨D, f, hD, hl, hr, hs, hf⟩ := p1hh_exists_chart_at hL hst A hc lab ht
  exact ⟨D, f, hD, hl, hr, hs, fun v y z w hw => by rw [hf, hw]; exact hA w z⟩

end Chart

/-! ## 4. Witness -/

/-- The untwisted centre has the areas `∫ ω`, `0`, `0`. -/
lemma p1hh_std_cls : P1hhCls (P1hdTw.of chain3.X p1Std) := by
  have hg : ∀ v : Fin (chain3.k + 1), v ≠ 0 →
      (𝕊).area omS2 (fun z => p1hhV (P1hdTw.of chain3.X p1Std) (NTSph.comp chain3.k v z))
        (pt 0) = 0 := fun v hv => by
    refine p1so_area_const (X := 𝕊) _ fun y _ => ?_
    rw [p1hhV_ghost _ hv, p1hhV_ghost _ hv]; rfl
  refine ⟨?_, ?_, ?_⟩
  · have e : (fun z : S2 => p1hhV (P1hdTw.of chain3.X p1Std) (NTSph.comp chain3.k 0 z)) = ncMU :=
      funext fun z => (p1hhV_main _ z).trans (p1Mob_std z)
    rw [← p1hh_area_Vv 0 (pt 0), e]
    exact (p1hs_class_iff (pt 0)).1 p1hs_class_id
  · rw [← p1hh_area_Vv 1 (pt 0)]; exact hg 1 (by decide)
  · rw [← p1hh_area_Vv 2 (pt 0)]; exact hg 2 (by decide)

/-- **Witness**: a chart of the untwisted centre with all the properties used for the uniformizer
`p1hhUnif`, and a chart with the radius conditions, for every labelling of the marked points. -/
theorem p1hh_exists_ok (lab : Equiv.Perm (Fin 3)) :
    ∃ C : NTChart chain3 ntCentre3, (∀ j, C.A.s0 j = 1) ∧ C.L = p1NLoc ∧ C.δ = nodeWeights ∧
      P1csgStab C ∧ ∃ D : P1hhDat, D.lab = lab ∧ P1hhOK C D := by
  obtain ⟨C, h1, -, hL, -, hδ, e, hσ⟩ := p1corner_chart
  have hst := p1corner_stab e hσ
  obtain ⟨D, -, hD, hl, -⟩ := p1hh_exists_chart_at hL hst (P1hdTw.of chain3.X p1Std)
    p1hh_std_cls lab one_pos
  exact ⟨C, h1, hL, hδ, hst, D, hl, hD⟩

end GWMemoir
