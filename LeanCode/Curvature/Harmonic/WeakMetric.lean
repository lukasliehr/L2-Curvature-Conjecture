import Curvature.Harmonic.RicciEquation
import Curvature.Weighted.WeakCalculus.Classical

/-!
# Weak harmonic Ricci-flat metrics and classical recovery

`st:harmonic-a:weak-ricci-flat`. The two coordinate equations hold
almost everywhere for the same first and second weak derivatives.
The first derivative is taken in the outermost slot of an ordered pair.
-/

open Filter MeasureTheory Metric Set Finset TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.RicciCoordinates
open Weighted (LocalL2 vol)

abbrev Region₃ := Opens (X 3)

def contractionGauge (B : Mat 3) (H : Jet 3) (j : Fin 3) :=
  ∑ a, ∑ b, B a b * (H a b j - (1/2:ℝ) * H j a b)

structure Comparable (Ω : Region₃) (Λ : ℝ) (g : X 3 → Mat 3) : Prop where
  lower : 1 ≤ Λ
  continuous : ContinuousOn g Ω
  symmetric : ∀ x ∈ Ω, (g x).IsSymm
  bounds : ∀ x ∈ Ω, ∀ v : X 3, Λ⁻¹ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ g x *ᵥ v.ofLp ∧
    v.ofLp ⬝ᵥ g x *ᵥ v.ofLp ≤ Λ * ‖v‖ ^ 2

structure OrderedJets (Ω : Region₃) (g : X 3 → Mat 3) (H : X 3 → Jet 3)
    (K : X 3 → Fin 3 → Jet 3) : Prop where
  value : LocalL2 Ω g
  first : ∀ i, LocalL2 Ω (fun x => H x i)
  second : ∀ i j, LocalL2 Ω (fun x => K x i j)
  weak₁ : ∀ i, Sobolev.HasWeakDeriv volume Ω [axis i] g (fun x => H x i)
  weak₂ : ∀ i j, Sobolev.HasWeakDeriv volume Ω [axis i,axis j] g (fun x => K x i j)

def Equations (Ω : Region₃) (g : X 3 → Mat 3) (H : X 3 → Jet 3)
    (K : X 3 → Fin 3 → Jet 3) : Prop :=
  ∀ᵐ x ∂vol Ω, (∀ j, contractionGauge (g x)⁻¹ (H x) j = 0) ∧
    ∀ i j, principal (g x)⁻¹ (K x) i j = 2 * Q (g x)⁻¹ (H x) i j

def WeakHarmonicRicciFlat (Ω : Region₃) (Λ : ℝ) (g : X 3 → Mat 3) : Prop :=
  Comparable Ω Λ g ∧ ∃ H K, OrderedJets Ω g H K ∧ Equations Ω g H K

variable {Ω : Region₃} {Λ : ℝ} {g : X 3 → Mat 3} {H H' : X 3 → Jet 3}
    {K K' : X 3 → Fin 3 → Jet 3}

theorem Comparable.positive (h : Comparable Ω Λ g) (x : X 3) (hx : x ∈ Ω) : (g x).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr (h.symmetric x hx))
  intro v hv
  rw [star_trivial]
  let w : X 3 := WithLp.toLp 2 v
  have hw : w ≠ 0 := fun he => hv (congrArg WithLp.ofLp he)
  exact lt_of_lt_of_le (mul_pos (inv_pos.mpr (zero_lt_one.trans_le h.lower))
    (sq_pos_of_pos (norm_pos_iff.mpr hw))) (h.bounds x hx w).1

theorem OrderedJets.unique (a : OrderedJets Ω g H K) (b : OrderedJets Ω g H' K') :
    H =ᵐ[vol Ω] H' ∧ K =ᵐ[vol Ω] K' := by
  have h₁ (i) := (a.weak₁ i).unique (b.weak₁ i)
  have h₂ (i j) := (a.weak₂ i j).unique (b.weak₂ i j)
  constructor
  · filter_upwards [ae_all_iff.mpr h₁] with x hx using funext hx
  · filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (h₂ i)] with x hx
    exact funext fun i => funext (hx i)

theorem Equations.congr (he : Equations Ω g H K) (a : OrderedJets Ω g H K)
    (b : OrderedJets Ω g H' K') : Equations Ω g H' K' := by
  obtain ⟨h₁,h₂⟩ := a.unique b
  filter_upwards [he,h₁,h₂] with x hx h₁ h₂
  rw [← h₁,← h₂]
  exact hx

theorem Metric₂.orderedJets (h : Metric₂ g Ω) :
    OrderedJets Ω g (grad g) (hess g) := by
  have hs : ContDiffOn ℝ (↑(2:ℕ) : ℕ∞ω) g Ω := by simpa using h.regular
  have he (i j : Fin 3) : ContinuousOn (fun x => hess g x i j) Ω :=
    ((h.part_regular j).continuousOn_fderiv_of_isOpen h.isOpen le_rfl).clm_apply continuousOn_const
  exact ⟨fun _ hK hc => Sobolev.memLp_two_of_continuousOn hs.continuousOn hK hc,
    fun i _ hK hc => Sobolev.memLp_two_of_continuousOn (h.part_regular i).continuousOn hK hc,
    fun i j _ hK hc => Sobolev.memLp_two_of_continuousOn (he i j) hK hc,
    fun i => Sobolev.directional_weak hs (vs := [axis i]) (by simp),
    fun i j => Sobolev.directional_weak hs (vs := [axis i,axis j]) le_rfl⟩

theorem Metric₂.gauge_continuous (h : Metric₂ g Ω) (j : Fin 3) :
    ContinuousOn (gauge g j) Ω := by
  have hd (i k l : Fin 3) : ContinuousOn (fun x => grad g x i k l) Ω :=
    (coord_regular (h.part_regular i) k l).continuousOn
  exact continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ =>
    (coord_regular h.inverse_regular a b).continuousOn.mul
      ((hd a b j).sub (continuousOn_const.mul (hd j a b)))

theorem Metric₂.ricci_continuous (h : Metric₂ g Ω) (i j : Fin 3) :
    ContinuousOn (fun x => ricci g x i j) Ω := by
  have hd (a k l m : Fin 3) : ContinuousOn (part a (Γ g k l m)) Ω :=
    ((h.Γ_regular k l m).continuousOn_fderiv_of_isOpen h.isOpen le_rfl).clm_apply continuousOn_const
  have hc := fun k i j => (h.Γ_regular k i j).continuousOn
  simp only [ricci,Matrix.of_apply]
  exact (((continuousOn_finsetSum univ (fun k _ => hd k k i j)).sub
    (continuousOn_finsetSum univ fun k _ => hd i k k j)).add
    (continuousOn_finsetSum univ fun k _ => continuousOn_finsetSum univ fun a _ =>
      (hc k k a).mul (hc a i j))).sub
    (continuousOn_finsetSum univ fun k _ => continuousOn_finsetSum univ fun a _ =>
      (hc k i a).mul (hc a k j))

theorem weak_iff_classical (hc : Comparable Ω Λ g) (hs : ContDiffOn ℝ 2 g Ω) :
    WeakHarmonicRicciFlat Ω Λ g ↔
      ∀ y ∈ Ω, (∀ k : Fin 3, laplace g (fun z => z k) y = 0) ∧ ricci g y = 0 := by
  have hm : Metric₂ g Ω := ⟨Ω.isOpen,hs,hc.symmetric,fun y hy => (hc.positive y hy).det_pos.ne'⟩
  have h := classical_harmonic_iff Ω.isOpen hs hc.positive
  constructor
  · rintro ⟨_,H,K,hk,he⟩
    have hh := he.congr hk hm.orderedJets
    have hg (y) (hy : y ∈ Ω) (j) : gauge g j y = 0 :=
      Measure.eqOn_open_of_ae_eq (μ := volume) (f := gauge g j) (g := fun _ => 0)
        (hh.mono fun _ hx => hx.1 j) Ω.isOpen (hm.gauge_continuous j) continuousOn_const hy
    have hR (i j) : (fun y => ricci g y i j) =ᵐ[vol Ω] fun _ => 0 := by
      filter_upwards [hh,ae_restrict_mem Ω.isOpen.measurableSet] with y hy hy'
      have hi := harmonic_ricci Ω.isOpen hs hc.positive hg hy' i j
      have hh' := hy.2 i j
      unfold principal at hh'
      linarith
    have h₁ : Metric₁ g Ω := ⟨Ω.isOpen,hs.of_le (by norm_num),hc.positive⟩
    intro x hx
    refine ⟨(h₁.harmonic_iff hx).mpr (hg x hx),?_⟩
    ext i j
    exact Measure.eqOn_open_of_ae_eq (hR i j) Ω.isOpen
      (hm.ricci_continuous i j) continuousOn_const hx
  · intro hn
    exact ⟨hc,_,_,hm.orderedJets,(ae_restrict_mem Ω.isOpen.measurableSet).mono
      fun x hx => h.mp hn x hx⟩

end Curvature.RicciCoordinates
