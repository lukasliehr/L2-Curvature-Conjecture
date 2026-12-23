import Curvature.Connection.Equations.BoxLaplacianSetting

/-!
# The square of the lapse in front of the wave operator

For `st:fd171-2:laplacian`. The lapse equation and `dn = na` give `Δ(n²F) = n²(ΔF + 4a·dF + 2VF)`
with `V = |k|² + |a|²`. The combination `4 div a - 2V` of scalar derivatives is a fixed
combination of products of two connection entries.
-/

open Module Set
open scoped ContDiff
noncomputable section

namespace Curvature.Connection

universe u v w

open Family

namespace FrameAlgebra

variable {B : Type*} [CommRing B] [Algebra ℝ B] {E : FrameAlgebra B} (h : Vacuum E)
include h

/-- The leaf Laplacian of `n²F`. -/
theorem lap_square_mul (F : B) : E.lap ((E.n:B)^2 * F) =
    (E.n:B)^2 * (E.lap F + 4 * ∑ i, E.a i * E.d i F + 2 * (E.kk + ∑ i, E.a i ^ 2) * F) := by
  have hd (i : Fin 3) : E.d i ((E.n:B)^2) = 2 * (E.n:B)^2 * E.a i := by
    rw [sq,der_mul,E.d_n]
    ring
  have hl : E.lap ((E.n:B)^2) = 2 * (E.n:B)^2 * (E.kk + ∑ i, E.a i ^ 2) := by
    have hs : ∑ j, E.d j (E.n:B) * E.d j (E.n:B) = (E.n:B)^2 * ∑ i, E.a i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [E.d_n]; ring
    rw [sq,E.laplacian_mul,h.lap_n,hs]
    ring
  have hs : ∑ j, E.d j ((E.n:B)^2) * E.d j F = 2 * (E.n:B)^2 * ∑ i, E.a i * E.d i F := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hd]; ring
  rw [E.laplacian_mul,hl,hs]
  ring

/-- The divergence of the acceleration and the square lengths. -/
theorem acceleration_potential_mem : 4 * ∑ i, E.d i (E.a i) - 2 * (E.kk + ∑ i, E.a i ^ 2) ∈
    E.cls ℝ (conn * conn) := by
  have ha := accel_trace h.lap_n
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib] at ha
  have hs : 4 * ∑ i, E.d i (E.a i) - 2 * (E.kk + ∑ i, E.a i ^ 2) =
      (2:ℝ) • E.kk - (6:ℝ) • ∑ i, E.a i ^ 2 + (4:ℝ) • ∑ i, E.β i * E.a i := by
    simp only [Algebra.smul_def,map_ofNat]
    linear_combination 4 * ha
  rw [hs]
  refine add_mem (sub_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_))
    (Submodule.smul_mem _ _ ?_)
  · exact sum_mem fun i _ => sum_mem fun j _ => by
      rw [sq]
      exact mem_mul (E.k_conn ℝ i j) (E.k_conn ℝ i j)
  · exact sum_mem fun i _ => by
      rw [sq]
      exact mem_mul (E.accel_time ℝ i) (E.accel_time ℝ i)
  · exact sum_mem fun i _ => mem_mul (E.β_conn ℝ i) (E.accel_time ℝ i)

end FrameAlgebra

/-- The coefficients of `4 div a - 2V`, chosen before the frame. -/
theorem acceleration_potential_list : ∃ q : (conn * conn).Index → ℝ, ∀ m : VacuumFrame.{u},
    4 * ∑ i, m.frame.d i (m.frame.a i) - 2 * (m.frame.kk + ∑ i, m.frame.a i ^ 2) =
      ∑ h, q h • m.frame.value (conn * conn) h := by
  obtain ⟨q,hq⟩ := FrameAlgebra.exists_values (fun m : VacuumFrame.{u} => m.frame)
    (FrameAlgebra.acceleration_potential_mem allVacuum_vacuum.{u})
  refine ⟨q,fun m => Eq.trans ?_ (hq m)⟩
  have h : m.proj.map (4 * ∑ i, allVacuum.d i (allVacuum.a i) -
      2 * (allVacuum.kk + ∑ i, allVacuum.a i ^ 2)) = 4 * ∑ i, m.frame.d i (m.frame.a i) -
        2 * (m.frame.kk + ∑ i, m.frame.a i ^ 2) := by
    simp only [map_sub,map_mul,map_add,map_sum,map_pow,map_ofNat,m.proj.kk,m.proj.a,m.proj.d]
  exact h.symm

namespace Setting

variable {E : Type v} {H : Type w} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

/-- `Δ(n²F) = n²(ΔF + 4a·dF + 2VF)` on smooth functions. -/
theorem lap_square_mul (hv : C.metric.Vacuum) {F : M → ℝ} (hF : SmoothScalar I F) (z : M) :
    C.lap (fun y => Curvature.lapse I g t y ^ 2 * F y) z = Curvature.lapse I g t z ^ 2 *
      (C.lap F z + 4 * ∑ i, C.a i z * C.d F z i + 2 * (C.normSqK z + C.normSqA z) * F z) := by
  let G : smoothAlgebra I M := ⟨F,hF⟩
  have h := congrArg (ev I z) (FrameAlgebra.lap_square_mul (C.algebra_vacuum hv) G)
  have h₂ : ev I z (2 : smoothAlgebra I M) = 2 := map_ofNat (ev I z) 2
  have h₄ : ev I z (4 : smoothAlgebra I M) = 4 := map_ofNat (ev I z) 4
  have hl : (((C.algebra.n : smoothAlgebra I M)^2 * G : smoothAlgebra I M)).1 =
      fun y => Curvature.lapse I g t y ^ 2 * F y := funext fun y => by
    refine (map_mul (ev I y) _ G).trans ?_
    rw [map_pow,C.ev_n]
    rfl
  have hA : ∑ i, C.a i z ^ 2 = C.normSqA z := rfl
  have hG : ev I z G = F z := rfl
  simp only [map_mul,map_add,map_sum,map_pow,h₂,h₄,C.ev_lap,C.ev_n,C.ev_a,C.ev_d,C.ev_kk,hl,hA,
    hG] at h
  exact h

/-- The combination `4 div a - 2V` in a setting. -/
theorem potential_eq {q : (conn * conn).Index → ℝ} (hv : C.metric.Vacuum)
    (hq : ∀ m : VacuumFrame.{u}, 4 * ∑ i, m.frame.d i (m.frame.a i) -
      2 * (m.frame.kk + ∑ i, m.frame.a i ^ 2) = ∑ h, q h • m.frame.value (conn * conn) h)
    (z : M) : 4 * ∑ i, C.d (C.a i) z i - 2 * (C.normSqK z + C.normSqA z) =
      ∑ h, q h * C.value (conn * conn) h z := by
  have h : 4 * ∑ i, C.algebra.d i (C.algebra.a i) -
      2 * (C.algebra.kk + ∑ i, C.algebra.a i ^ 2) =
        ∑ h, q h • C.algebra.value (conn * conn) h := hq (C.vacuumFrame hv)
  have h' := (congrArg (ev I z) h).trans (C.ev_values q z)
  have h₂ : ev I z (2 : smoothAlgebra I M) = 2 := map_ofNat (ev I z) 2
  have h₄ : ev I z (4 : smoothAlgebra I M) = 4 := map_ofNat (ev I z) 4
  have ha (i : Fin 3) : (C.algebra.a i).1 = C.a i := funext fun q => C.ev_a q i
  have hA : ∑ i, C.a i z ^ 2 = C.normSqA z := rfl
  simp only [map_sub,map_mul,map_add,map_sum,map_pow,h₂,h₄,C.ev_a,C.ev_d,C.ev_kk,ha,hA] at h'
  exact h'

end Setting

end Curvature.Connection
