import Curvature.Wave.GeometricSetting

/-!
# Torsion and parallelism on the wave chart

Lemma 18.13(1)–(2) (`st:wave:levi-civita`). Differentiate symmetry on
the actual domain. All matrix identities below hold for the resulting
derivatives at either cap, without an ambient extension of the metric.
-/

open Matrix
open scoped Matrix.Norms.L2Operator Matrix
noncomputable section

namespace Curvature.Wave.CoordinateMetric

variable {d : ℕ} (M : CoordinateMetric d) {p : Point d}

theorem derivative_symm (hp : p ∈ M.domain.carrier) (i : Fin (d+1)) :
    (M.domain.derivative i M.g p).IsSymm := by
  ext j k
  rw [transpose_apply,← M.derivative_metric i k j hp]
  exact ((((M.smooth 1).has hp i).coeff j k).congr hp
    (fun q hq => (M.lorentz q hq).symm.apply j k)).eq hp

theorem torsion_free (hp : p ∈ M.domain.carrier) (i j k : Fin (d+1)) :
    M.Γ p i k j = M.Γ p j k i := by
  rw [christoffel,christoffel]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [(M.derivative_symm hp l).apply i j,add_comm (M.domain.derivative i M.g p j l)]

theorem christoffel_lower (hp : p ∈ M.domain.carrier) (i : Fin (d+1)) :
    M.g p * M.Γ p i = M.firstKind p i := by
  rw [Γ,← Matrix.mul_assoc,(M.lorentz p hp).right,Matrix.one_mul]

theorem compatibility (hp : p ∈ M.domain.carrier) (i : Fin (d+1)) :
    M.domain.derivative i M.g p = (M.Γ p i)ᵀ * M.g p + M.g p * M.Γ p i := by
  have he := congrArg Matrix.transpose (M.christoffel_lower hp i)
  rw [transpose_mul,(M.lorentz p hp).symm.eq] at he
  rw [he,M.christoffel_lower hp i]
  ext j k
  simp only [firstKind,Matrix.add_apply,transpose_apply,Matrix.of_apply]
  rw [(M.derivative_symm hp i).apply j k]
  ring

theorem parallel_metric (hp : p ∈ M.domain.carrier) (i : Fin (d+1)) :
    M.lowerD M.g p i = 0 := by
  rw [lowerD,M.compatibility hp,add_sub_cancel_left,sub_self]

theorem inverse_has (hp : p ∈ M.domain.carrier) (i : Fin (d+1)) :
    M.domain.HasPartial i (fun q => (M.g q)⁻¹)
      (-(M.Γ p i * (M.g p)⁻¹) - (M.g p)⁻¹ * (M.Γ p i)ᵀ) p := by
  have hd := ((M.smooth 1).has hp i).inv (M.lorentz p hp).det_neg.ne
  rw [M.compatibility hp i,Matrix.neg_mul,Matrix.neg_mul,Matrix.mul_add,
    ← Matrix.mul_assoc (M.g p)⁻¹ (M.g p), (M.lorentz p hp).left,Matrix.one_mul,
    Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,(M.lorentz p hp).right,
    Matrix.mul_one] at hd
  convert hd using 1
  abel

theorem parallel_inverse (hp : p ∈ M.domain.carrier) (i : Fin (d+1)) :
    M.upperD (fun q => (M.g q)⁻¹) p i = 0 := by
  rw [upperD,(M.inverse_has hp i).eq hp]
  abel

theorem trace_compatibility (hp : p ∈ M.domain.carrier) (i : Fin (d+1)) :
    ((M.g p)⁻¹ * M.domain.derivative i M.g p).trace = 2 * (M.Γ p i).trace := by
  rw [M.compatibility hp,Matrix.mul_add,← Matrix.mul_assoc (M.g p)⁻¹ (M.g p),
    (M.lorentz p hp).left,Matrix.one_mul,trace_add,
    ← Matrix.mul_assoc,trace_mul_comm _ (M.g p),← Matrix.mul_assoc,(M.lorentz p hp).right,
    Matrix.one_mul,trace_transpose,two_mul]

end Curvature.Wave.CoordinateMetric
