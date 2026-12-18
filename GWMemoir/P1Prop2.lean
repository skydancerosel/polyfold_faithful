import GWMemoir.P1Prop1

/-!
# Theorem 3.22 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`: the smooth chart and the ghost-bubble charts near `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (the chart
family is Hausdorff and proper), for the family `P1GData2` and the field `ends` of `P1G2Proper`
(`GWMemoir.P1Glob2T3`) at the ghost-bubble charts `N_{s,j}`: the points of `N_{s,j}` whose objects
are isomorphic to objects of the smooth chart near a point `o` do not accumulate at the nodal
stratum `a = 0`.

## The stabilization point

An object of `N_{s,j}` (centre `c`) over `a ≠ 0` is `u_x = M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹` on the
sphere model of `S_a`.  The stabilization point `e₁` of the main sphere goes to `-e₂`, where the
cut-off of the gluing is `1` and `η` vanishes (`η ∈ E_{u₀}`): **`p1prop_nstU_sig`**,
`u_x(-e₂) = M_c(e₁) = c₁`.

## Bubbling

An isomorphism `N_{s,j}(x) ≅ Ψ_sm(p, ξ)` over `a ≠ 0` is `M_{W(a)}⁻¹`: `u_{p,ξ} = u_x ∘ M_{W(a)}`
(`p1nst_iso_iff_ne`).  So `u_{p,ξ}(M_{W(a)}⁻¹(-e₂)) = c₁`, while `M_{W(a)}⁻¹(-e₂) → e_m` as
`a → 0` (`p1prop_mobInv_W`, `m` the label of the main sphere) and the maps of the smooth chart
near `o` take values near `p_m` close to `e_m`, uniformly (`p1prop_sm_near`).  Hence:

* **`p1prop_N_near_zero`**: if the value `o_m` of `o` at the main label is not `c₁`, there are an
  open `U ∋ o` and `a₀ > 0` such that no point of `N_{s,j}` with `|a| < a₀` has an object
  isomorphic to an object at a point of `U`.  Over `a = 0` the domains have a node
  (`p1nst_isEmpty_zero`).

## The field `ends` at the ghost-bubble charts

* **`p1prop_ends_N_ev`**: if one value of `o` at a marked point is more than `εN` away from the
  value of the centre (`c₀` at the main label, `c₂` at the ghost labels), then `o` has an open
  neighbourhood no object of which is isomorphic to an object of `N_{s,j}` (`P1esNRad`);
  `p1prop_ends_T_ev`: the same for the charts `T_j` at `D₁₂₃` with `εT`.
* `P1G2EndsGl D i o`: the closure condition of `ends` at the points of `O_i` over `a ≠ 0` off the
  overlap with the smooth chart (the targets not on the nodal stratum).
* **`p1prop_ends_N`**: `ends` at `o` for `N_{s,j}` from `P1G2EndsGl`, when `o_m ≠ c₁`
  (`t4g_closedAt_of_closed` with the closed set `{|a| ≥ a₀}`); **`p1prop_ends_N'`**: also when
  `o_m = c₁` and `d(c₁, c₀) > εN` (by `p1prop_ends_N_ev`).
* Witnesses: `p1prop_exists_ne_sig` (points `o` with `o_m ≠ c₁`), `p1prop_endsGl_of_ev`
  (`P1G2EndsGl` holds at the points off the image of the evaluation of the chart).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The image of the stabilization point -/

section Sig

variable {c : p1Conf3} {r : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}

/-- **The object over `a ≠ 0` at the image `-e₂` of the stabilization point**:
`u_x(-e₂) = M_c(e₁) = c₁`. -/
theorem p1prop_nstU_sig (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 ≠ 0) :
    p1nstU c β x (-pt 2) = p1Pt c 1 := by
  have ha := p1nst_half hA δ h0 hmono hD hG hσ hδ0 hβ x
  have hmi : nodeSa_mobInv (nodeSa_c x.1.1) (-pt 2) = pt 1 := by simp [nodeSa_mobInv]
  have hb : nodeSec_b β (glLength x.1.1) (nodeU_chart (pt 1)) = 1 := by
    rw [nodeU_chart_pt1]
    refine nodeSec_b_eq_one hβ Complex.I_ne_zero ?_
    have hR := Neck.two_le_glLength ha0 ha
    rw [Complex.norm_I]
    exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  have hη := (p1NEta_spec hA δ h0 hmono hD x.1.2).2.2.2
  change p1Mob c (p1NGl β x.1.1 (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x.1.2))
    (nodeSa_mobInv (nodeSa_c x.1.1) (-pt 2))) = p1Pt c 1
  rw [hmi, p1NGl_of_one _ hb]
  change p1Mob c (p1NLoc.ex ⟨p1NFold (Sum.inl (pt 1)), p1NEta hA δ h0 hmono hD x.1.2
    (Sum.inl (pt 1))⟩) = p1Pt c 1
  rw [hη]
  change p1Mob c (p1NLoc.ex ⟨pt 1, 0⟩) = p1Pt c 1
  rw [p1NLoc.ex_zero, p1Mob_eval]

end Sig

/-! ## 2. Values at the marked points on the family -/

lemma p1prop_dist_pt (p q : p1Conf3) (i : Fin 3) : dist (p1Pt p i) (p1Pt q i) ≤ dist p q := by
  have e : dist p q = dist (p : S2 × S2 × S2) q := rfl
  rw [e]
  fin_cases i
  · change dist (p : S2 × S2 × S2).1 (q : S2 × S2 × S2).1 ≤ _
    rw [Prod.dist_eq]
    exact le_max_left _ _
  · change dist (p : S2 × S2 × S2).2.1 (q : S2 × S2 × S2).2.1 ≤ _
    rw [Prod.dist_eq, Prod.dist_eq]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · change dist (p : S2 × S2 × S2).2.2 (q : S2 × S2 × S2).2.2 ≤ _
    rw [Prod.dist_eq, Prod.dist_eq]
    exact (le_max_right _ _).trans (le_max_right _ _)

section Family

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- The objects of the smooth chart take at `eᵢ` the value `pᵢ`. -/
lemma p1prop_sm_ev (p : (p1g2Psi D .sm).O) (i : Fin 3) :
    ((p1g2Psi D .sm).obj p).1.u (((p1g2Psi D .sm).obj p).1.dom.marked i) = p1Pt p.1 i :=
  p1SmU_eval D.hAs D.δs D.h0s D.hmonos p.1 p.2.down.1 i

/-- The value of the centre of `N_{s,j}` at the label `i`: `c₀` at the main label, `c₂` at the
ghost labels. -/
abbrev p1propNc (s : Fin 3) (j : Fin nN) (i : Fin 3) : S2 :=
  if i = p1NMain s then p1Pt (D.cN s j) 0 else p1Pt (D.cN s j) 2

lemma p1prop_N_ev (s : Fin 3) (j : Fin nN) (x : (p1g2Psi D (.N s j)).O) (i : Fin 3) :
    dist (((p1g2Psi D (.N s j)).obj x).1.u (((p1g2Psi D (.N s j)).obj x).1.dom.marked i))
      (p1propNc D s j i) < D.εN :=
  p1es_N_ev D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0 isCutoff_stdCutoff s
    (D.hRN s j) (D.hSN s j) D.h1 (D.hEN s j) x i

lemma p1prop_T_ev (j : Fin nT) (x : (p1g2Psi D (.T j)).O) (i : Fin 3) :
    dist (((p1g2Psi D (.T j)).obj x).1.u (((p1g2Psi D (.T j)).obj x).1.dom.marked i))
      (p1Mob (D.cT j) (pt 2)) < D.εT :=
  p1es_T_ev D.CT D.hle isCutoff_stdCutoff (D.hΛT j) (D.hRT j) (D.hST j) D.hE D.hT1 (D.hΛo j)
    (D.hκT j) (D.hρT j) (D.hET j) x i

lemma p1prop_continuous_pt (i : Fin 3) :
    Continuous (fun p : (p1g2Psi D .sm).O => p1Pt p.1 i) := by
  have h : Continuous (fun p : (p1g2Psi D .sm).O => (p.1 : S2 × S2 × S2)) :=
    continuous_subtype_val.comp continuous_fst
  fin_cases i
  · exact continuous_fst.comp h
  · exact continuous_fst.comp (continuous_snd.comp h)
  · exact continuous_snd.comp (continuous_snd.comp h)

lemma p1prop_continuous_xi :
    Continuous (fun p : (p1g2Psi D .sm).O => p.2.down.1) :=
  continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd)

lemma p1prop_continuous_a (s : Fin 3) (j : Fin nN) :
    Continuous (fun x : (p1g2Psi D (.N s j)).O => x.down.1.1) :=
  continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown)

/-! ## 3. Bubbling at the ghost-bubble charts -/

/-- **An isomorphism with an object of the smooth chart over `a ≠ 0`**: the map of the smooth
object takes the value `c₁` at `M_{W(a)}⁻¹(-e₂)`. -/
theorem p1prop_N_iso_sig (s : Fin 3) (j : Fin nN) (p : (p1g2Psi D .sm).O)
    (x : (p1g2Psi D (.N s j)).O)
    (f : StableMap.Iso ((p1g2Psi D .sm).obj p).1 ((p1g2Psi D (.N s j)).obj x).1)
    (ha0 : x.down.1.1 ≠ 0) :
    p1SmU D.hAs D.δs D.h0s D.hmonos p.1 p.2.down.1
        (p1MobInv (p1nstWx s x.down ha0) (-pt 2)) = p1Pt (D.cN s j) 1 := by
  have h := (p1nst_iso_iff_ne (β := stdCutoff) (hβ := isCutoff_stdCutoff) (hAs := D.hAs)
    s (D.hRN s j) x.down ha0 p.1 p.2.down.1
    (p1SmB_lt D.hAs D.δs D.h0s D.hmonos D.rSm_le p.2.down)).1 ⟨f.symm⟩
    (p1MobInv (p1nstWx s x.down ha0) (-pt 2))
  rw [p1Mob_p1MobInv, p1prop_nstU_sig x.down ha0] at h
  exact h

/-- **Bubbling at `N_{s,j}`**: if the value `o_m` of `o` at the label `m` of the main sphere is
not the value `c₁` of the centre at the stabilization point, then there are an open `U ∋ o` and
`a₀ > 0` such that no point `x` of `N_{s,j}` with `|a| < a₀` has an object isomorphic to an
object at a point of `U`. -/
theorem p1prop_N_near_zero (s : Fin 3) (j : Fin nN) (o : (p1g2Psi D .sm).O)
    (ho : p1Pt o.1 (p1NMain s) ≠ p1Pt (D.cN s j) 1) :
    ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧ o ∈ U ∧ ∃ a₀ > 0, ∀ p ∈ U,
      ∀ x : (p1g2Psi D (.N s j)).O, ‖x.down.1.1‖ < a₀ →
        IsEmpty (StableMap.Iso ((p1g2Psi D .sm).obj p).1 ((p1g2Psi D (.N s j)).obj x).1) := by
  set m := p1NMain s
  set g := dist (p1Pt o.1 m) (p1Pt (D.cN s j) 1) with hg
  have hg0 : 0 < g := dist_pos.2 ho
  obtain ⟨ρ, hρ, δ', hδ', hnear⟩ := p1prop_sm_near D.hAs D.δs D.h0s D.hmonos o.1 o.2.down.1 m
    (ε := g / 3) (by positivity)
  obtain ⟨a₀, ha₀, hW⟩ := p1prop_mobInv_W s hδ'
  refine ⟨{p | dist p.1 o.1 < min ρ (g / 3) ∧ ‖p.2.down.1 - o.2.down.1‖ < ρ}, ?_, ?_, a₀, ha₀, ?_⟩
  · exact (isOpen_lt (continuous_fst.dist continuous_const) continuous_const).inter
      (isOpen_lt ((p1prop_continuous_xi D).sub continuous_const).norm continuous_const)
  · refine ⟨?_, ?_⟩
    · rw [dist_self]; exact lt_min hρ (by positivity)
    · rw [sub_self, norm_zero]; exact hρ
  rintro p ⟨hp1, hp2⟩ x hx
  refine ⟨fun f => ?_⟩
  by_cases ha0 : x.down.1.1 = 0
  · exact (p1nst_isEmpty_zero s (D.hRN s j) x.down ha0
      (p1nst_sm_nodes (hAs := D.hAs) p.1 p.2.down.1
        (p1SmB_lt D.hAs D.δs D.h0s D.hmonos D.rSm_le p.2.down) _)).false f.symm
  have e := p1prop_N_iso_sig D s j p x f ha0
  have hy := hW x.down.1.1 ha0 (p1nst_half _ _ _ _ _ _ _ _ _ x.down) hx
  have h1 := hnear p.1 p.2.down.1 (hp1.trans_le (min_le_left _ _)) hp2 _ hy
  rw [e] at h1
  have h2 : dist (p1Pt o.1 m) (p1Pt p.1 m) < g / 3 := by
    rw [dist_comm]
    exact (p1prop_dist_pt p.1 o.1 m).trans_lt (hp1.trans_le (min_le_right _ _))
  have h1' : dist (p1Pt p.1 m) (p1Pt (D.cN s j) 1) < g / 3 := by rw [dist_comm]; exact h1
  linarith [dist_triangle (p1Pt o.1 m) (p1Pt p.1 m) (p1Pt (D.cN s j) 1)]

/-! ## 4. The field `ends` -/

/-- **`ends` off the image of the evaluation of `N_{s,j}`**: if the value of `o` at some label
`i` is more than `εN` away from the value of the centre, a neighbourhood of `o` has no object
isomorphic to an object of `N_{s,j}`. -/
theorem p1prop_ends_N_ev (s : Fin 3) (j : Fin nN) (o : (p1g2Psi D .sm).O) {i : Fin 3}
    (hi : D.εN < dist (p1Pt o.1 i) (p1propNc D s j i)) :
    ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧ o ∈ U ∧
      (∀ p ∈ U, ∀ x, IsEmpty (StableMap.Iso ((p1g2Psi D .sm).obj p).1
        ((p1g2Psi D (.N s j)).obj x).1)) ∧
      T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D (.N s j)) U := by
  have hE : ∀ p : (p1g2Psi D .sm).O, D.εN < dist (p1Pt p.1 i) (p1propNc D s j i) →
      ∀ x, IsEmpty (StableMap.Iso ((p1g2Psi D .sm).obj p).1 ((p1g2Psi D (.N s j)).obj x).1) :=
    fun p hp x => ⟨fun f => by
      have h := p1prop_N_ev D s j x i
      rw [p1es_iso_marked f, p1prop_sm_ev] at h
      linarith⟩
  exact ⟨_, isOpen_lt continuous_const ((p1prop_continuous_pt D i).dist continuous_const), hi,
    hE, t4g_closedAt_of_isEmpty_on hE⟩

/-- **`ends` off the image of the evaluation of `T_j`**: if the value of `o` at some label is
more than `εT` away from `c₂ = M_{cT j}(e₂)`. -/
theorem p1prop_ends_T_ev (j : Fin nT) (o : (p1g2Psi D .sm).O) {i : Fin 3}
    (hi : D.εT < dist (p1Pt o.1 i) (p1Mob (D.cT j) (pt 2))) :
    ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D (.T j)) U := by
  have hE : ∀ p : (p1g2Psi D .sm).O, D.εT < dist (p1Pt p.1 i) (p1Mob (D.cT j) (pt 2)) →
      ∀ x, IsEmpty (StableMap.Iso ((p1g2Psi D .sm).obj p).1 ((p1g2Psi D (.T j)).obj x).1) :=
    fun p hp x => ⟨fun f => by
      have h := p1prop_T_ev D j x i
      rw [p1es_iso_marked f, p1prop_sm_ev] at h
      linarith⟩
  exact ⟨_, isOpen_lt continuous_const ((p1prop_continuous_pt D i).dist continuous_const), hi,
    t4g_closedAt_of_isEmpty_on hE⟩

/-- **The closure condition of `ends` at the glued points off the overlap**: `o` has an open
neighbourhood `U` such that every point `q` of `O_i` over `a ≠ 0` whose object is isomorphic to
no object of the smooth chart has a neighbourhood whose objects are isomorphic to no object at a
point of `U`.  (Stated for the ghost-bubble charts, where `a` is the first coordinate.) -/
def P1G2EndsGl (s : Fin 3) (j : Fin nN) (o : (p1g2Psi D .sm).O) : Prop :=
  ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧ o ∈ U ∧ ∀ q : (p1g2Psi D (.N s j)).O,
    q.down.1.1 ≠ 0 → q ∉ p1g2V D (.N s j) →
      ∀ᶠ q' in 𝓝 q, ∀ p ∈ U, IsEmpty (StableMap.Iso ((p1g2Psi D .sm).obj p).1
        ((p1g2Psi D (.N s j)).obj q').1)

/-- **`ends` at `N_{s,j}` from the glued part**: when `o_m ≠ c₁`, the closure condition at the
nodal stratum holds (`p1prop_N_near_zero`), and `P1G2EndsGl` gives the rest. -/
theorem p1prop_ends_N (s : Fin 3) (j : Fin nN) (o : (p1g2Psi D .sm).O)
    (ho : p1Pt o.1 (p1NMain s) ≠ p1Pt (D.cN s j) 1) (hgl : P1G2EndsGl D s j o) :
    ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D (.N s j)) U := by
  obtain ⟨U₁, hU₁, hoU₁, a₀, ha₀, hA⟩ := p1prop_N_near_zero D s j o ho
  obtain ⟨U₂, hU₂, hoU₂, hG⟩ := hgl
  refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hoU₁, hoU₂⟩, ?_⟩
  refine t4g_closedAt_of_closed (K := {x | a₀ ≤ ‖x.down.1.1‖})
    (isClosed_le continuous_const (p1prop_continuous_a D s j).norm) ?_ ?_
  · intro p hp q ⟨f⟩
    by_contra hq
    exact (hA p hp.1 q (not_le.1 hq)).false f
  · intro q hq hE
    have ha0 : q.down.1.1 ≠ 0 := fun h => by
      have : a₀ ≤ ‖q.down.1.1‖ := hq
      rw [h, norm_zero] at this
      linarith
    have hV : q ∉ p1g2V D (.N s j) := by
      rintro ⟨z, ⟨f⟩⟩
      exact (hE z).false f.symm
    filter_upwards [hG q ha0 hV] with q' h p hp
    exact h p hp.2

/-- **`ends` at `N_{s,j}`**, also when `o_m = c₁` and `d(c₁, c₀) > εN`. -/
theorem p1prop_ends_N' (s : Fin 3) (j : Fin nN) (o : (p1g2Psi D .sm).O)
    (ho : p1Pt o.1 (p1NMain s) = p1Pt (D.cN s j) 1 →
      D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0))
    (hgl : P1G2EndsGl D s j o) :
    ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D (.N s j)) U := by
  by_cases h : p1Pt o.1 (p1NMain s) = p1Pt (D.cN s j) 1
  · have hi : D.εN < dist (p1Pt o.1 (p1NMain s)) (p1propNc D s j (p1NMain s)) := by
      have e : p1propNc D s j (p1NMain s) = p1Pt (D.cN s j) 0 := if_pos rfl
      rw [e, h]
      exact ho h
    obtain ⟨U, hU, hoU, -, hC⟩ := p1prop_ends_N_ev D s j o hi
    exact ⟨U, hU, hoU, hC⟩
  · exact p1prop_ends_N D s j o h hgl

/-! ## 5. Witnesses -/

/-- **`P1G2EndsGl` holds at the points off the image of the evaluation of the chart.** -/
theorem p1prop_endsGl_of_ev (s : Fin 3) (j : Fin nN) (o : (p1g2Psi D .sm).O) {i : Fin 3}
    (hi : D.εN < dist (p1Pt o.1 i) (p1propNc D s j i)) : P1G2EndsGl D s j o := by
  obtain ⟨U, hU, hoU, hE, -⟩ := p1prop_ends_N_ev D s j o hi
  exact ⟨U, hU, hoU, fun _ _ _ => Eventually.of_forall fun q' p hp => hE p hp q'⟩

/-- The cyclic shift `(e₁, e₂, e₀)` of the standard triple. -/
def p1propShift : p1Conf3 :=
  p1propConf (fun i => pt (i + 1)) (by
    intro i j h
    have := pt_injective h
    simpa using this)

/-- **Points `o` with `o_m ≠ c₁` exist**: the standard triple or its cyclic shift, with `ξ = 0`.
-/
theorem p1prop_exists_ne_sig (s : Fin 3) (j : Fin nN) :
    ∃ o : (p1g2Psi D .sm).O, p1Pt o.1 (p1NMain s) ≠ p1Pt (D.cN s j) 1 := by
  have h0 : (0 : (p1H0 D.hAs D.δs D.h0s D.hmonos) 0) ∈ p1SmB D.hAs D.δs D.h0s D.hmonos D.rSm :=
    mem_ball_self D.rSm_pos
  by_cases h : (pt (p1NMain s) : S2) = p1Pt (D.cN s j) 1
  · refine ⟨(p1propShift, ULift.up ⟨0, h0⟩), ?_⟩
    have e : p1Pt p1propShift (p1NMain s) = pt (p1NMain s + 1) := by fin_cases s <;> rfl
    change p1Pt p1propShift (p1NMain s) ≠ _
    rw [e, ← h]
    intro e
    have := pt_injective e
    fin_cases s <;> simp [p1NMain] at this
  · refine ⟨(p1Std, ULift.up ⟨0, h0⟩), ?_⟩
    have e : p1Pt p1Std (p1NMain s) = pt (p1NMain s) := by
      fin_cases s <;> rfl
    rw [e]
    exact h

end Family

end GWMemoir
