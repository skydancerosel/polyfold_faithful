import GWMemoir.P1BunR3

/-!
# The fibre maps near one node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.55,
pp. 57–60), Lemma 3.17 (pp. 72–74), §4 (pp. 101–121) and Theorem 1.12.  Source and target are
described by pairs `(W_q, Φ_q)` on `S² ⊔ S²` as in `GWMemoir.P1BunR3`, glued with the parameters
`a(q)` and `a'(q)`, and `D_q`, `C_q` are the domain maps with `E' = g ∘ E ∘ D`.

* `P1brcFar.pre`: the far interface along an sc-smooth map of the parameters;
* **`p1brc_exists_T`**: near a point with `a = 0` there is an sc-smooth family of fibre maps
  `F ↦ F'` with `⊕_{a'} Φ'(F') = dg (⊕_a Φ(F)) dD`, and with the same relation on the second sphere
  if `a' = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

section Pre

variable {C : NTChart sphTree2 ntCentre2}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {V V₂ : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W W₂ : ScBanach}
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  {m₀ : ℕ} {X : NodalSurface m₀} {Y : ScBanach} {Rp : Form E2 X → Y 0 → Prop}
  {An : Form E2 X → Prop}

/-- **The far interface along a map of the parameters.** -/
theorem P1brcFar.pre {Wq : (parDom V W) 0 → twoSpheres.S → S2}
    {Fm : (parDom V W) 0 → Form E2 X → Form E2 twoSpheres} {H : ℝ} {G : Set ((parDom V₂ W₂) 0)}
    {f : (parDom V₂ W₂) 0 → (parDom V W) 0} {q₀ : (parDom V₂ W₂) 0} (hG : IsOpen G) (hq : q₀ ∈ G)
    (hf : IsScSmooth (E := parDom V₂ W₂) (F := parDom V W) G f)
    (Q : P1brcFar C hAs Y Rp An Wq Fm (f q₀) H) :
    P1brcFar C hAs Y Rp An (fun q => Wq (f q)) (fun q => Fm (f q)) q₀ H := by
  obtain ⟨χ, G₁, ξ, m, NA, NB, hχ, hG₁, h0, hm, hl, hc, hs, hNA, hNB, H1⟩ := Q
  have hG' : IsOpen (G ∩ f ⁻¹' G₁) := hf.isSc1.isSc0.continuousOn_base.isOpen_inter_preimage hG hG₁
  have hd : IsScDomain (parDom V₂ W₂) (G ∩ f ⁻¹' G₁) := (relOpen_of_isOpen hG').isScDomain
  have hf' : IsScSmooth (E := parDom V₂ W₂) (F := parDom V W) (G ∩ f ⁻¹' G₁) f :=
    hf.of_subset hd inter_subset_left
  have hmt : MapsTo f (G ∩ f ⁻¹' G₁) G₁ := fun q hq => hq.2
  exact ⟨χ, G ∩ f ⁻¹' G₁, fun q => ξ (f q), fun q => m (f q), fun q => NA (f q),
    fun q => NB (f q), hχ, hG', ⟨hq, h0⟩,
    IsScSmooth.comp hd (relOpen_of_isOpen hG₁).isScDomain hm hf' hmt, fun u => hl _,
    fun u hu => hc _ hu.2, hs, p1by_fib_pre hG' hG₁ hf' hmt hNA, p1by_fib_pre hG' hG₁ hf' hmt hNB,
    fun u hu => H1 _ hu.2⟩

end Pre

section Main

variable (C : NTChart sphTree2 ntCentre2) (hC1 : ∀ o, C.A.s0 o = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (GS : GlueData As)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono) (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {Bt : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck Bt)
  (hDB : P1NDense hB C.δ C.h0 C.hmono) (hGB : GlueCharts Bt) (hsB : ∀ j, Bt.s0 j = 1)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}
  {P Pn : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Pn] [NormedSpace ℝ Pn] [FiniteDimensional ℝ Pn]

set_option hygiene false in
local notation "EA" => p1NEuSc hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "ηA" => p1NEta hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "EB" => p1NEuSc hB C.δ C.h0 C.hmono hDB
set_option hygiene false in
local notation "ηB" => p1NEta hB C.δ C.h0 C.hmono hDB
set_option hygiene false in
local notation "SS" => (parDom V W) 0

variable {G : Set SS} {a a' : SS → ℂ} {x : SS → (EA) 0} {x' : SS → (EB) 0}
  {g : HolAutS2} {Λ : Set P}
  {Dm Cm : P → S2D} {Nd Nc : P × S2 → S2} {κf : SS → P} {κn : SS → Pn} {B : Set Pn} {N : ℕ}
  {h₁ : ℝ} {Ψp Ψm : Pn × (ℝ × ℝ) → ℝ × ℝ} {Hr : ℝ}
  {m₁ m₂ : ℕ} {X : NodalSurface m₁} {X' : NodalSurface m₂} {Y Y' : ScBanach}
  {Rp : Form E2 X → Y 0 → Prop} {An : Form E2 X → Prop}
  {Rp' : Form E2 X' → Y' 0 → Prop} {An' : Form E2 X' → Prop}
  {Wq Wq' : SS → twoSpheres.S → S2} {Fm : SS → Form E2 X → Form E2 twoSpheres}
  {Fm' : SS → Form E2 X' → Form E2 twoSpheres}
  {In : ScOperator Y (ntFib C)} {Out' : ScOperator (ntFib C) Y'}

/-- The value of the pulled-back form of the near section is the one of the pair. -/
lemma p1brc4_near {b : ℂ} (hb : ‖b‖ < 1 / 2) {η : Section E2 twoSpheres}
    {W₁ : twoSpheres.S → S2} {Φ μ : Form E2 twoSpheres} (g : HolAutS2) (D : S2D)
    (h1 : ∀ z : S2, 399 / 400 ≤ p1nsHt z → p1bxPre η (Sum.inl z) = W₁ (Sum.inl z))
    (h2 : ∀ w : S2, p1bxPre η (Sum.inr w) = W₁ (Sum.inr w))
    (h3 : ∀ z : S2, 399 / 400 ≤ p1nsHt z → Φ (Sum.inl z) = (p1bu1M η z).comp (μ (Sum.inl z)))
    (h4 : ∀ w : S2, Φ (Sum.inr w) = (p1bxKM η w).comp (μ (Sum.inr w))) {z : S2}
    (hz : 399 / 400 ≤ p1nsHt (D z)) :
    p1bxOmP g D b η μ z = p1bucRp b W₁ Φ g D z := by
  have e : p1bxOmP g D b η μ z = p1bucRp b (p1bxPre η) (p1bucOm η μ) g D z := by
    change (g.d (p1bxMP b η (D z))).comp (zwPull D (p1bxWP b η μ) z) = _
    rw [p1buc6_WP hb]; rfl
  rw [e]
  exact p1buc7_Rp_congr (p1buc6_mcongr hb (h1 _ hz) fun _ _ => h2 _)
    (p1buc6_congr hb (h1 _ hz) (h3 _ hz).symm fun _ _ => ⟨h2 _, (h4 _).symm⟩)

set_option maxHeartbeats 1600000 in
include hC1 hAs GS hG hs1 hGB hsB in
/-- **The fibre maps near one node.** -/
theorem p1brc_exists_T
    (H : P1brcTr C hA hD hB hDB G a a' x x' g Λ Dm Cm Nd Nc κf κn B N h₁ Ψp Ψm Hr)
    {b₀ : (p1ndtD2 C.δ C.h0 C.hmono) 0} (hb₀ : P1bxBg C.δ C.h0 C.hmono b₀)
    (hbs : b₀ ∈ (p1ndtD2 C.δ C.h0 C.hmono).smooth)
    {r : ℝ} (hr0 : 0 < r) {u₀ : SS} (hu₀ : u₀ ∈ G) (h0 : a u₀ = 0)
    (hr : P1bwtRad hA C.δ C.h0 C.hmono hD As (x u₀) r)
    (hr' : P1bwtRad hB C.δ C.h0 C.hmono hDB As (x' u₀) r)
    (hsm : ∀ᶠ y in 𝓝 (x u₀), P1bxSmN C.δ C.h0 C.hmono hA hD y) (hHr : Hr < 1)
    (Ns : P1brcIn C hA hD Y Rp An G Wq Fm x In)
    (Nt : P1brcOu C hB hDB Y' Rp' G Wq' Fm' x' Out')
    (Fs : ∀ t < 1, P1brcFar C hAs Y Rp An Wq Fm u₀ t)
    (Ft : ∀ t < 1, P1brcFar C hAs Y' Rp' An' Wq' Fm' u₀ t)
    (hDh : ∀ q ∈ G, ∀ z, Hr ≤ p1nsHt z → 399 / 400 ≤ p1nsHt (Dm (κf q) z))
    (hrel : ∀ q ∈ G, ∀ z, p1bucPm (a' q) (Wq' q) z = g.φ (p1bucPm (a q) (Wq q) (Dm (κf q) z)))
    (hcj : ∀ q ∈ G, a q ≠ 0 → ∀ w, Cm (κf q) w = t4kI (a q) (Dm (κf q) (t4kI (a' q) w)))
    (hRadd : ∀ F₁ F₂ w₁ w₂, Rp' F₁ w₁ → Rp' F₂ w₂ → Rp' (F₁ + F₂) (w₁ + w₂))
    (hFadd : ∀ q F₁ F₂, Fm' q (F₁ + F₂) = Fm' q F₁ + Fm' q F₂) :
    ∃ (G' : Set SS) (T : SS → Y 0 →L[ℝ] Y' 0), IsOpen G' ∧ u₀ ∈ G' ∧ G' ⊆ G ∧
      P1BvFib G' T ∧ ∀ q ∈ G', ∀ (F : Form E2 X) (w : Y 0), An F → Rp F w →
        ∃ F' : Form E2 X', Rp' F' (T q w) ∧
          (∀ z, p1bucPf (a' q) (Wq' q) (Fm' q F') z =
            p1bucRp (a q) (Wq q) (Fm q F) g (Dm (κf q)) z) ∧
          (a' q = 0 → ∀ w : S2, Fm' q F' (Sum.inr w) =
            p1bucRm (a q) (Wq q) (Fm q F) g (Cm (κf q)) w) := by
  obtain ⟨Sm, hSm⟩ := p1brc2_high hHr
  obtain ⟨S, S', G₁, T, hS, hS1, hS4, hG₁, hu₁, hG₁G, hT, hTr⟩ := p1brc_exists_near C hC1 hAs hA hD
    hG hs1 hB hDB hGB hsB H hb₀ hbs hr0 hu₀ h0 hr hr' hsm hHr Sm
  have hHS : Hr ≤ p1nnHs S := hSm.trans (p1nnHs_mono' hS)
  obtain ⟨χ, G₂, ξ, m, NA, NB₀, hχ, hG₂, hu₂, hm, hl, hc, hs, hNA, -, hF₂⟩ := Fs _ (p1nnHs_lt_one S')
  obtain ⟨χ', G₃, ξ', m', NA₀, NB, hχ', hG₃, hu₃, hm', hl', hc', hs', -, hNB, hF₃⟩ :=
    Ft _ (p1nnHs_lt_one (S + 1))
  set G₄ : Set SS := G₁ ∩ (G₂ ∩ G₃) with hG₄
  have hG₄o : IsOpen G₄ := hG₁.inter (hG₂.inter hG₃)
  have hu₄ : u₀ ∈ G₄ := ⟨hu₁, hu₂, hu₃⟩
  have hd₄ : IsScDomain (parDom V W) G₄ := (relOpen_of_isOpen hG₄o).isScDomain
  have h1 : (fun _ => 1 : Fin 1 → ℝ) ≠ 0 := fun e => one_ne_zero (congrFun e 0)
  have hΩ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ fun y => 1 - p1bxTh S (χ'.symm y) :=
    contMDiff_const.sub ((contMDiff_p1nsCut (p1nnHs S) (p1nnHs (S + 1))).comp χ'.symm.contMDiff)
  obtain ⟨G₅, hG₅, hu₅, hG₅s, -, R, hR, hRr⟩ := p1brc_exists_far (d := 1) hAs C.δ C.h0 C.hmono GS
    (u₀ := u₀) (G := G₄) hG₄o hu₄ (m := m) (m' := m') (l := fun _ _ => 1) (Λl := univ)
    isOpen_univ (mem_univ _) h1 (hm.of_subset hd₄ fun q hq => hq.2.1)
    (hm'.of_subset hd₄ fun q hq => hq.2.2) hl hl' (fun u hu => hc u hu.2.1)
    (fun u hu => hc' u hu.2.2) hs hs' g (Ω := fun p => 1 - p1bxTh S (χ'.symm p.2))
    (fun b _ y => (hΩ.comp contMDiff_snd).contMDiffAt) H.Λ_open
    (Nf := fun p => χ (Nd (p.1, χ'.symm p.2)))
    (fun κ hκ y => χ.contMDiff.contMDiffAt.comp (κ, y)
      (ContMDiffAt.comp (I' := 𝓘(ℝ, P).prod 𝓘(ℝ, E2)) (κ, y) (H.Nd_smooth κ hκ (χ'.symm y))
        (contMDiffAt_fst.prodMk (χ'.symm.contMDiff.comp contMDiff_snd).contMDiffAt)))
    (D := fun κ => p1brcConj χ χ' (Dm κ))
    (fun κ hκ y => congrArg χ (H.Nd_eq κ hκ (χ'.symm y)))
    (H.κf_smooth.of_subset hd₄ fun q hq => hG₁G hq.1) (H.maps hu₀)
  obtain ⟨ε, hε, hεS⟩ := p1bx17_small_b S
  have hca : ContinuousOn a' G := H.a'_smooth.isSc1.isSc0.continuousOn_base
  set G₆ : Set SS := G₅ ∩ a' ⁻¹' Metric.ball 0 ε with hG₆
  have hG₅G : G₅ ⊆ G := hG₅s.trans fun q hq => hG₁G hq.1
  have hG₆o : IsOpen G₆ := (hca.mono hG₅G).isOpen_inter_preimage hG₅ Metric.isOpen_ball
  have hu₆ : u₀ ∈ G₆ := ⟨hu₅, by
    change a' u₀ ∈ Metric.ball 0 ε
    rw [H.zero hu₀ h0]; exact Metric.mem_ball_self hε⟩
  have h61 : G₆ ⊆ G₁ := fun q hq => (hG₅s hq.1).1
  have h62 : G₆ ⊆ G₂ := fun q hq => (hG₅s hq.1).2.1
  have h63 : G₆ ⊆ G₃ := fun q hq => (hG₅s hq.1).2.2
  refine ⟨G₆, fun q => (NB q).comp ((R q).comp (NA q)) +
    (Out' 0 : (ntFib C) 0 →L[ℝ] Y' 0).comp ((T q).comp (In 0 : Y 0 →L[ℝ] (ntFib C) 0)), hG₆o, hu₆,
    fun q hq => hG₅G hq.1, ?_, fun q hq F w hAF hw => ?_⟩
  · exact P1BvFib.add hG₆o
      (P1BvFib.comp hG₆o (hNB.mono hG₆o h63) (P1BvFib.comp hG₆o (hR.mono hG₆o fun q hq => hq.1)
        (hNA.mono hG₆o h62)))
      (P1BvFib.comp hG₆o (P1BvFib.op hG₆o Out') (P1BvFib.comp hG₆o (hT.mono hG₆o h61)
        (P1BvFib.op hG₆o In)))
  have hqG : q ∈ G := hG₅G hq.1
  obtain ⟨hfar, hnear⟩ := hTr q (h61 hq)
  have ha := H.neck.lt_half q hqG
  have ha' := H.neck.lt_half' q hqG
  have hz := H.neck.zero_iff q hqG
  -- the near part
  obtain ⟨μ, hμa, hμr, hμ⟩ := Ns.inp F w hAF hw
  obtain ⟨hμ1, hμ2⟩ := hμ q hqG
  obtain ⟨μ', hμ'r, m1, m2, m3⟩ := hnear μ _ hμa hμr
  obtain ⟨F₂, hF₂r, hF₂q⟩ := Nt.out μ' _ hμ'r
  obtain ⟨n1, n2, n3⟩ := hF₂q q hqG
  -- the far part
  obtain ⟨hU, hx, hA', -⟩ := hF₂ q (h62 hq)
  obtain ⟨hU', hx', -, hB'⟩ := hF₃ q (h63 hq)
  obtain ⟨ν, hνa, hνr, hν⟩ := hA' F w hAF hw
  obtain ⟨k1, k2⟩ := p1brc3_far (g := g) (D := Dm (κf q)) (χ := χ) (χ' := χ') (a := a q)
    (a' := a' q) (W := Wq q) (W' := Wq' q) (Φ := Fm q F) (S := S) (ν := ν) hU' hx hx' hν
    (hrel q hqG) le_rfl hfar
  have hDc : P1BvgHol (p1brcConj χ χ' (Dm (κf q))) :=
    p1bv_holo_trans hχ'.symm (p1bv_holo_trans (H.holD _ (H.maps hqG)) hχ)
  have hϖa := p1bx7F_anti (g := g) hDc hU' k1 hνa
  have hϖr := hRr q hq.1 ν _ hϖa hνr
  obtain ⟨F₁, hF₁r, f1, f2, f3⟩ := hB' _ _ hϖa hϖr fun y hy => by
    refine ContinuousLinearMap.ext fun v => ?_
    refine (p1bx7F_apply ν (k1 (χ' y)) v).trans ?_
    rw [χ'.symm_apply_apply, p1bxTh_one hy.le, sub_self, zero_smul]; rfl
  refine ⟨F₁ + F₂, hRadd _ _ _ _ hF₁r hF₂r, ?_⟩
  rw [hFadd]
  have hhigh : ∀ z, a' q = 0 ∨ zyB (a' q) z ≠ 1 → a' q ≠ 0 → Hr ≤ p1nsHt z := fun z hz' h0' => by
    by_contra hc'
    have hb := (hεS (a' q) ⟨h0', ha'⟩ (by simpa using hq.2)).1 z ((not_le.1 hc').le.trans hHS)
    exact (hz'.resolve_left h0') hb
  have hS400 : p1nnHs S < 1 := p1nnHs_lt_one S
  refine p1brc3_glue (S := S) hS4 hz ha ha' (hcj q hqG) (Nt.wl q hqG) (Nt.wr q hqG)
    (fun z h => (hfar z h).2.2) (fun z => ?_) f3 n1 n2 n3 m1 (fun z hW hz' => ?_) fun w hW => ?_
  · by_cases ht : p1nsHt z ≤ p1nnHs (S + 1)
    · exact (f1 z ht).trans (k2 z)
    · rw [f2 z (not_le.1 ht), p1bxTh_one (not_le.1 ht).le, sub_self, zero_smul]
  · have h9 : 399 / 400 ≤ p1nsHt z := hS4.trans hz'.le
    have e1 := m2 z hW (by linarith)
    rw [p1brc4_near ha g (Dm (κf q)) (Ns.wl q hqG) (Ns.wr q hqG) hμ1 hμ2
      (hDh q hqG z (hHS.trans hz'.le)), p1buc6_MP,
      p1buc6_mcongr ha' (Nt.wl q hqG z h9) fun _ _ => Nt.wr q hqG _] at e1
    exact e1
  · rw [m3 w hW]
    have eM : p1bxOmM g (Cm (κf q)) (a q) (ηA (x q)) μ w =
        p1bucRm (a q) (p1bxPre (ηA (x q))) (p1bucOm (ηA (x q)) μ) g (Cm (κf q)) w := by
      change (g.d (p1bxMM (a q) (ηA (x q)) (Cm (κf q) w))).comp
        (zwPull (Cm (κf q)) (p1bxWM (a q) (ηA (x q)) μ) w) = _
      rw [p1buc6_WM ha]; rfl
    rw [eM, p1buc6_MM]
    by_cases h0' : a' q = 0
    · have h0'' := hz.1 h0'
      rw [p1buc6_Mm0 h0', p1buc6_Mm0 h0']
      refine congrArg₂ (fun (p : S2) (L : E2 →L[ℝ] E2) => (p1bxTo p).comp L) (Nt.wr q hqG w) ?_
      refine ContinuousLinearMap.ext fun v => ?_
      change g.d (p1bucMm (a q) (p1bxPre (ηA (x q))) (Cm (κf q) w))
        (p1bucMf (a q) (p1bxPre (ηA (x q))) (p1bucOm (ηA (x q)) μ) (Cm (κf q) w) _) =
        g.d (p1bucMm (a q) (Wq q) (Cm (κf q) w)) (p1bucMf (a q) (Wq q) (Fm q F) (Cm (κf q) w) _)
      rw [p1buc6_Mm0 h0'', p1buc6_Mm0 h0'', p1buc6_Mf0 h0'', p1buc6_Mf0 h0'']
      exact congrArg₂ (fun (p : S2) (L : E2 →L[ℝ] E2) => g.d p (L _))
        (Ns.wr q hqG (Cm (κf q) w)) (hμ2 (Cm (κf q) w)).symm
    · have h0'' : a q ≠ 0 := fun e => h0' (hz.2 e)
      have hy : Hr ≤ p1nsHt (t4kI (a' q) w) := hhigh _ (Or.inr (hW.resolve_left h0')) h0'
      have hy4 : 399 / 400 ≤ p1nsHt (Dm (κf q) (t4kI (a' q) w)) := hDh q hqG _ hy
      have e1 : p1bucMm (a' q) (p1bxPre (ηB (x' q))) w = p1bucMm (a' q) (Wq' q) w := by
        have hS9 : 399 / 400 ≤ p1nsHt (t4kI (a' q) w) := by
          by_contra hc'
          have hb := (hεS (a' q) ⟨h0', ha'⟩ (by simpa using hq.2)).1 (t4kI (a' q) w)
            ((not_le.1 hc').le.trans hS4)
          exact (hW.resolve_left h0') hb
        have h3 := p1buc6_mcongr (z := t4kI (a' q) w) ha' (Nt.wl q hqG _ hS9)
          fun _ _ => Nt.wr q hqG _
        rw [p1buc6_Pm1 h0', p1buc6_Pm1 h0'] at h3
        rw [p1buc6_Mm1 h0', p1buc6_Mm1 h0', h3]
      rw [e1, ← p1buc7_conj ⟨h0'', ha⟩ (hcj q hqG h0''), ← p1buc7_conj ⟨h0'', ha⟩ (hcj q hqG h0'')]
      congr 1
      have e2 : p1bucRp (a q) (p1bxPre (ηA (x q))) (p1bucOm (ηA (x q)) μ) g (Dm (κf q))
          (t4kI (a' q) w) = p1bucRp (a q) (Wq q) (Fm q F) g (Dm (κf q)) (t4kI (a' q) w) :=
        p1buc7_Rp_congr (p1buc6_mcongr ha (Ns.wl q hqG _ hy4) fun _ _ => Ns.wr q hqG _)
          (p1buc6_congr ha (Ns.wl q hqG _ hy4) (hμ1 _ hy4).symm
            fun _ _ => ⟨Ns.wr q hqG _, (hμ2 _).symm⟩)
      exact congrArg (fun L : E2 →L[ℝ] E2 => L.comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI (a' q)) w : E2 →L[ℝ] E2)) e2

end Main

end GWMemoir
