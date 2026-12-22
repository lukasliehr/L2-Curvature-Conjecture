import Curvature.Exterior.GraphLapse.Coefficients.Products

/-!
# Uniform coefficient jets for the graph lapse equation

Lemma 70.17 (`st:fd094-1:graph-lapse`), coefficient estimates.
Use a family indexed by all allowed fields and evaluation points
at a fixed order and bound. The common constant is chosen before
the domain, the metric, the second form, the point and the weight.
-/

open Filter Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Exterior.GraphLapse

open Angular (Space)
open Parabolic.Graph (Field)
open Einstein (Mat)
open Graph (JetBound)
open Optical.JetProducts (jet jet_le term mono)
open Weighted.TensorChange (Comparable)

private structure Sample (q : ℕ) (K : ℝ) where
  U : Set Space
  h : Field
  l : Field
  z : Space
  b : ℝ
  ho : IsOpen U
  hh : ContDiffOn ℝ ∞ h U
  hl : ContDiffOn ℝ ∞ l U
  hp : ∀ y ∈ U, (h y).PosDef
  hz : z ∈ U
  hc : Comparable (h z) (1/2) 2
  hb : b ∈ Icc (0:ℝ) 2
  jh : jet (q+1) (fun y => h y - 1) z ≤ K*b
  jl : jet (q+1) l z ≤ K*b

namespace Sample

variable {q : ℕ} {K : ℝ}

private theorem inverse (q : ℕ) (hK : 0 ≤ K) :
    JetBound q (fun r : Sample q K => r.z) (fun _ => 1) (fun r => A r.h) := by
  refine ⟨fun r => (smooth_A r.hh r.hp).contDiffAt (r.ho.mem_nhds r.hz), fun _ => zero_le_one,
    fun j hj => ⟨InverseJets.C 3 2 ((K+2)^2) q,
      zero_le_one.trans (InverseJets.one_le ..),fun r => ?_⟩⟩
  have hc : Comparable (r.h r.z) (2:ℝ)⁻¹ 2 := by rw [← one_div]; exact r.hc
  have he : r.b ≤ K + 2 := r.hb.2.trans (le_add_of_nonneg_left hK)
  have hh : jet q (fun y => r.h y - 1) r.z ≤ (K+2) * r.b :=
    ((mono (Nat.le_succ q)).trans r.jh).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) r.hb.1)
  rw [mul_one]
  exact (term hj).trans (PhaseInverse.inverse_jet r.ho r.hh r.hz
    (Matrix.isHermitian_iff_isSymm.mp (r.hp _ r.hz).isHermitian) hc one_le_two
    (by positivity) he hh)

private theorem derivative (q : ℕ) (hK : 0 ≤ K) :
    JetBound (F := Chart.Lin Space (Mat 3)) q (fun r : Sample q K => r.z)
      (fun _ => 1) (fun r => fderiv ℝ r.h) := by
  have hh : JetBound (q+1) (fun r : Sample q K => r.z) (fun _ => 1)
      (fun r y => r.h y - 1) := by
    refine ⟨fun r => (r.hh.contDiffAt (r.ho.mem_nhds r.hz)).sub contDiffAt_const,
      fun _ => zero_le_one,fun j hj => ⟨K*2,by positivity,fun r => ?_⟩⟩
    rw [mul_one]
    exact ((term hj).trans r.jh).trans (mul_le_mul_of_nonneg_left r.hb.2 hK)
  exact hh.derivative.congr fun _ => .of_forall fun _ => fderiv_sub_const _

private theorem second (q : ℕ) (hK : 0 ≤ K) :
    JetBound q (fun r : Sample q K => r.z) (fun r => r.b) (fun r => r.l) :=
  ⟨fun r => r.hl.contDiffAt (r.ho.mem_nhds r.hz),fun r => r.hb.1,
    fun _ hj => ⟨K,hK,fun r => (term (hj.trans (Nat.le_succ q))).trans r.jl⟩⟩

end Sample

/-- Only the inverse and derivative values at the indicated point are
used in the estimates. There is no positive lower bound on b. -/
theorem coefficients (q : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {U : Set Space} {h l : Field} {z : Space} {b : ℝ},
      IsOpen U → ContDiffOn ℝ ∞ h U → ContDiffOn ℝ ∞ l U → (∀ y ∈ U, (h y).PosDef) →
      z ∈ U → Comparable (h z) (1/2) 2 → b ∈ Icc (0:ℝ) 2 →
      jet (q+1) (fun y => h y - 1) z ≤ K*b → jet (q+1) l z ≤ K*b →
      jet q (A h) z ≤ D ∧ jet q (B h) z ≤ D ∧ jet q (W h l) z ≤ D*b^2 := by
  have ha := Sample.inverse q hK
  obtain ⟨C₀,h₀,he₀⟩ := ha.uniform
  obtain ⟨C₁,_,he₁⟩ := (Coefficients.drift ha (Sample.derivative q hK)).uniform
  obtain ⟨C₂,_,he₂⟩ := (Coefficients.potential ha (Sample.second q hK)).uniform
  refine ⟨max C₀ (max C₁ C₂),h₀.trans (le_max_left _ _),?_⟩
  intro U h l z b ho hh hl hp hz hc hb jh jl
  let r : Sample q K := ⟨U,h,l,z,b,ho,hh,hl,hp,hz,hc,hb,jh,jl⟩
  refine ⟨jet_le fun i hi => ?_,jet_le fun i hi => ?_,jet_le fun i hi => ?_⟩
  · exact ((he₀ r i hi).trans_eq (mul_one _)).trans (le_max_left _ _)
  · exact ((he₁ r i hi).trans_eq (mul_one _)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (he₂ r i hi).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (sq_nonneg _))

end Curvature.Exterior.GraphLapse
