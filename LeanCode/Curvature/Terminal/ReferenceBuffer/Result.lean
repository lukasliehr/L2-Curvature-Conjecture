import Curvature.LowReference.Development.Basic
import Curvature.Terminal.ReferenceBuffer.CutFrame
import Curvature.Terminal.ReferenceBuffer.Phases
import Curvature.Terminal.ReferenceBuffer.SmallLeaf

/-!
# The initial reference buffer

Theorem `st:a20-reference-buffer:main`. There are absolute numbers `d₀ > 0` and `C₀ ≥ 1` with the
following property. For every prepared input of size `d ≤ d₀` the restriction of one common product
of the datum to an interval `[0,L]`, `0 < L ≤ 1`, is a selected product: a smooth admissible
normalized maximal development with a framed cover whose frame starts at `f₀`, with two phases that
start at `p_σ` and have a finite chart comparison, with the smooth slice-normalized potential, with
the bound `N_init ≤ C₀ d`, and with (S2) at every size `ε ∈ (0,1]` with `C₀ d ≤ ε`. It has one
coefficient record on `[0,L]` and on every prefix. The numbers are chosen before the choices of
Definition `st:fm198-2:prepared`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.ReferenceBuffer

open Coulomb.Buffer (transportCost)
open Harmonic (X)
open Initial.Annulus (Parameters)
open LowReference.Selected (BufferNumbers SelectedProduct)
open Propagation (CutDevelopment)

section Guarantee

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The initial guarantee of `st:a20-reference-buffer:main` with the numbers `N = (d₀,C₀)`. The
product is the restriction of a common product Y of Theorem `st:a15-common:development` to the times
`[0,L]`, and one coefficient record in the coordinates x holds on all prefixes. -/
def InitialGuarantee (P : InputChoices p) (N : BufferNumbers) : Prop :=
  ∀ D : PreparedInput P, D.d ≤ N.dbuf → ∃ (L : ℝ) (R : SelectedProduct.{0} N D L), L ≤ 1 ∧
    (∃ (b : ℝ) (H : ℕ → ℝ) (Y : CutDevelopment.{0,0} D.space.datum b) (j : R.M → Y.Y),
      IsCommon Y H ∧ IsPrefix Y L R.g R.t R.ι R.F j) ∧
    letI : MeasurableSpace R.M := borel R.M
    haveI : BorelSpace R.M := ⟨rfl⟩
    ∃ w : WindowConstants, ∀ s, 0 < s → s ≤ L →
      CoefficientWindow D.coordinates R.development 0 s w

/-- The weighted size of the physical pair is the size d of the input. -/
theorem prepared_pairSize {P : InputChoices p} (D : PreparedInput P) :
    pairSize D.metric D.second = ENNReal.ofReal D.d := by
  rw [D.ofReal_d,pairSize,D.components_eq.1,D.components_eq.2]
  rfl

end Guarantee

/-- The choice of the interval. For a threshold `γ > 0`, a cost `C ≥ 0` and a time `T > 0` there is
`L ∈ (0,1]` with `L ≤ T` and `(N + C L) exp(C L) ≤ γ` for every `N ≤ γ/4`. -/
theorem exists_interval {γ C T : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C) (hT : 0 < T) :
    ∃ L : ℝ, 0 < L ∧ L ≤ 1 ∧ L ≤ T ∧ ∀ N : ℝ, 0 ≤ N → N ≤ γ/4 →
      (N + C * L) * Real.exp (C * L) ≤ γ := by
  have hC₁ : 0 < C + 1 := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨min (min 1 T) (min (Real.log 2/(C+1)) (γ/4/(C+1))),by positivity,
    (min_le_left _ _).trans (min_le_left _ _),(min_le_left _ _).trans (min_le_right _ _),
    fun N hN hN' => ?_⟩
  set L := min (min 1 T) (min (Real.log 2/(C+1)) (γ/4/(C+1)))
  have hL : 0 < L := by positivity
  have h₁ : L * (C+1) ≤ Real.log 2 :=
    (le_div_iff₀ hC₁).mp ((min_le_right _ _).trans (min_le_left _ _))
  have h₂ : L * (C+1) ≤ γ/4 :=
    (le_div_iff₀ hC₁).mp ((min_le_right _ _).trans (min_le_right _ _))
  have h₃ : Real.exp (C * L) ≤ 2 := by
    rw [← Real.exp_log two_pos]
    exact Real.exp_le_exp.mpr (by linarith)
  have h₄ : N + C * L ≤ γ/2 := by linarith
  calc (N + C * L) * Real.exp (C * L) ≤ γ/2 * 2 :=
        mul_le_mul h₄ h₃ (Real.exp_pos _).le (by linarith)
    _ = γ := by ring

/-- **Theorem** `st:a20-reference-buffer:main`. -/
theorem reference_buffer : ∃ N : BufferNumbers, ∀ {c : Extension.Classical.Choices}
    {A : Extension.Classical.Setup c} {p : Parameters A} (P : InputChoices p),
      InitialGuarantee P N := by
  obtain ⟨C_D,hC_D,hdat⟩ := prepared_datum
  obtain ⟨δ_i,C_F,hδ,hC_F,hstart⟩ := start_frame.{0}
  obtain ⟨d_B,C_B,hd_B,hC_B,hinit⟩ := framed_initial.{0}
  have hγ : 0 < Coulomb.windowThreshold Coulomb.InitialFrame.sobolevConstant 1 :=
    Coulomb.windowThreshold_pos Coulomb.InitialFrame.one_le_sobolevConstant
  set γ := Coulomb.windowThreshold Coulomb.InitialFrame.sobolevConstant 1 with hγ'
  have h₃ : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hC_D' : 0 < C_D := zero_lt_one.trans_le hC_D
  have hC_F' : 0 < C_F := zero_lt_one.trans_le hC_F
  let C₀ : ℝ := max 1 (max C_D (max 1 C_B))
  have hC₀ : 1 ≤ C₀ := le_max_left _ _
  have hC₀' : 0 < C₀ := zero_lt_one.trans_le hC₀
  let δ_I : ℝ := min (min 1 (1/(2*√3*C_D))) (min δ_i (min d_B (γ/(4*C_F))))
  have hδ_I : 0 < δ_I := by positivity
  let N : BufferNumbers := ⟨min 1 (min δ_I (1/C₀)),C₀,by positivity,hC₀⟩
  refine ⟨N,fun {c A p} P D hd => ?_⟩
  have hd₁ : D.d ≤ 1 := hd.trans (min_le_left _ _)
  have hdI : D.d ≤ δ_I := hd.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd₂ : D.d ≤ 1/(2*√3*C_D) := hdI.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hd₃ : D.d ≤ δ_i := hdI.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd₄ : D.d ≤ d_B := hdI.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hd₅ : D.d ≤ γ/(4*C_F) := hdI.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))
  have hd₀ : 0 ≤ D.d := ENNReal.toReal_nonneg
  have hsize := prepared_pairSize D
  obtain ⟨-,-,-,-,-,-,hsum⟩ := hdat D
  have hsum := hsum hd₁
  have hr : Coulomb.IsRicci D.space.metric (1/2) :=
    prepared_ricci D hC_D ((le_self_add.trans le_self_add).trans hsum) hd₂
  obtain ⟨b,H,hb,hH,hY⟩ := common_realized D.coordinates
  obtain ⟨Y,hY⟩ := realized_iff.mp hY
  obtain ⟨p,w,hp,hpb,-,hS,hK,W⟩ := common_record D.coordinates (ricci_borel _ hr) hb hH hY
  obtain ⟨hs,hN⟩ := hstart W (hsize.trans_le (ENNReal.ofReal_le_ofReal hd₃))
  rw [hsize,← ENNReal.ofReal_mul hC_F'.le] at hN
  have hN' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_F'.le hd₀)).mp hN
  have hN₄ : C_F * D.d ≤ γ/4 := by
    refine (mul_le_mul_of_nonneg_left hd₅ hC_F'.le).trans_eq ?_
    field_simp
  obtain ⟨T₀,hT,C₁,-,hphase⟩ := record_phases D W
  obtain ⟨L,hL,hL₁,hLT,hLγ⟩ := exists_interval hγ
    (Coulomb.Buffer.transportCost_nonneg w.one_le_S w.nonneg) hT.1
  obtain ⟨S,W',hf,hn,hg,j,hj⟩ := framed_restriction Y W hpb hs hN' hL (hLT.trans hT.2.le) (by
    rw [show Coulomb.windowThreshold w.C_S w.K = γ by rw [hS,hK]]
    exact hLγ _ (mul_nonneg hC_F'.le hd₀) hN₄)
  obtain ⟨Q,hQ,hQ₀⟩ := hphase L S.framed.product hLT hn hg
  letI : MeasurableSpace S.M := borel S.M
  haveI : BorelSpace S.M := ⟨rfl⟩
  obtain ⟨V,hV⟩ := record_potential W' S.framed Q
  have hinit := hinit W' S.framed hV hf (hsize.trans_le (ENNReal.ofReal_le_ofReal hd₄))
  obtain ⟨hc,hsmall⟩ := leaf_small S.framed
  let R : SelectedProduct.{0} N D L := {
    admitted := ⟨hd,hs⟩
    M := S.M
    positive := S.positive
    g := S.g
    t := S.t
    ι := S.ι
    F := S.F
    development := S.development
    framed := S.framed
    coefficients := ⟨_,_,record_crossing W'⟩
    phases := Q
    comparison := ⟨C₁,hQ⟩
    B := V
    potential := hV.potential
    start_frame := hf
    start_phase := hQ₀
    data := fun ε hε hd => ⟨hc,hsmall (prepared_small D hε (hsum.trans
      (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) hd₀).trans hd))))⟩
    initial := by
      rw [hsize,← ENNReal.ofReal_mul hC_B.le] at hinit
      exact hinit.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hd₀)) }
  exact ⟨L,R,hL₁,⟨b,H,Y,j,hY,hj⟩,w,fun s hs hsL =>
    W'.restrict hs (Icc_subset_Icc_right hsL)⟩

end Curvature.Terminal.ReferenceBuffer
