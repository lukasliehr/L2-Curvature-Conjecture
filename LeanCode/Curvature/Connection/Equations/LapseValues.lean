import Curvature.Connection.Equations.Lapse
import Curvature.Connection.Equations.Temporal
import Curvature.Connection.Classes.Quadratic
import Curvature.Connection.Classes.Setting

/-!
# Lapse equations in a setting

Lemmas `st:connection:Ta-lemma`, `st:fm040-1:lapse` and
`st:connection:T-Delta-lemma` and Proposition `st:connection:Tn-prop`. The
leaf Laplacian of a function is the spacetime formula `lap`, which agrees
with the intrinsic Laplacian on every attached leaf. The commutator formula
uses only zero momentum and the lapse equation on the attained leaves.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection

namespace FrameAlgebra

open Family

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

theorem n_mem : (E.n : B) ∈ E.laurent := ⟨_, (E.coef_T 1).trans (by rw [zpow_one])⟩
theorem n_inv_mem : ((E.n⁻¹ : Bˣ) : B) ∈ E.laurent :=
  ⟨_, (E.coef_T (-1)).trans (by rw [zpow_neg_one])⟩

variable {E} in
/-- Laurent coefficients may be written as ring elements. -/
theorem laurent_mul {S : Family} {b x : B} (hb : b ∈ E.laurent) (hx : x ∈ E.cls E.laurent S) :
    b * x ∈ E.cls E.laurent S := Submodule.smul_mem _ (⟨b, hb⟩ : E.laurent) hx

theorem R_a_mem (K : Type*) [CommRing K] [Algebra K B] (i : Fin 3) :
    ∑ j, E.R i j * E.a j ∈ E.cls K (conn * conn) :=
  Submodule.sum_mem _ fun j _ => mem_mul (E.R_mem K i j) (mem_right (E.a_mem K j))

theorem T_a_mem (i : Fin 3) : E.T (E.a i) ∈ E.cls E.laurent (Family.lapse + conn * conn) := by
  rw [E.T_a]
  exact Submodule.add_mem _ (laurent_mul E.n_inv_mem (mem_left (E.value_mem _ Family.lapse i)))
    (mem_right (E.R_a_mem _ i))

theorem d_T_n_mem (i : Fin 3) : E.d i (E.T E.n) ∈ E.cls E.laurent (time.T + conn * conn) := by
  rw [E.d_T_n]
  exact laurent_mul E.n_mem (Submodule.sub_mem _
    (mem_left (E.value_mem _ time.T (i.succ, 0))) (mem_right (E.R_a_mem _ i)))

end FrameAlgebra

namespace Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

theorem ev_n_inv (p : M) : ev I p ((C.algebra.n⁻¹ : (smoothAlgebra I M)ˣ) : smoothAlgebra I M) =
    (Curvature.lapse I g t p)⁻¹ :=
  map_units_inv (ev I p).toMonoidHom C.algebra.n

theorem ev_kk (p : M) : ev I p C.algebra.kk = C.normSqK p := by
  simp only [FrameAlgebra.kk, frame_ev]
  rfl

theorem ev_el (i j : Fin 3) (p : M) : ev I p (C.algebra.el i j) = C.electric i j p := by
  rw [C.electric_F]
  exact congrArg (fun U : Mat => U i.succ 0) (C.evm_F (p := p) j.succ 0)

theorem ev_hessLeaf (f : smoothAlgebra I M) (i j : Fin 3) (p : M) :
    ev I p (C.algebra.hessLeaf f i j) = C.spatialHessian f.1 i j p := by
  simp only [FrameAlgebra.hessLeaf, frame_ev]
  rfl

/-- The normal derivative of the acceleration. -/
theorem T_acceleration (i : Fin 3) (p : M) : C.T (C.a i) p =
    (Curvature.lapse I g t p)⁻¹ * C.d (C.T (Curvature.lapse I g t)) p i +
      ∑ j, C.R i j p * C.a j p := by
  have h := congrArg (ev I p) (C.algebra.T_a i)
  have he : (C.algebra.a i).1 = C.a i := funext fun q => C.ev_a q i
  simp only [C.ev_n_inv, frame_ev, he] at h
  exact h

/-- Solving the same identity for the spatial derivative of `T n`. -/
theorem d_T_lapse (i : Fin 3) (p : M) : C.d (C.T (Curvature.lapse I g t)) p i =
    Curvature.lapse I g t p * (C.T (C.a i) p - ∑ j, C.R i j p * C.a j p) := by
  have h := congrArg (ev I p) (C.algebra.d_T_n i)
  have he : (C.algebra.a i).1 = C.a i := funext fun q => C.ev_a q i
  simp only [frame_ev, he] at h
  exact h

theorem T_acceleration_mem (i : Fin 3) :
    C.T (C.a i) ∈ C.cls C.laurent (.lapse + .conn * .conn) := by
  have h := C.cls_laurent (C.algebra.T_a_mem i)
  have he : (C.algebra.a i).1 = C.a i := funext fun q => C.ev_a q i
  rw [← he]
  exact h

theorem d_T_lapse_mem (i : Fin 3) :
    (fun p => C.d (C.T (Curvature.lapse I g t)) p i) ∈
      C.cls C.laurent (Family.time.T + .conn * .conn) :=
  C.cls_laurent (C.algebra.d_T_n_mem i)

/-- The lapse equation with the temporal Ricci component. -/
theorem laplacian_lapse (p : M) : C.lap (Curvature.lapse I g t) p =
    Curvature.lapse I g t p *
      (C.normSqK p + C.metric.ricciValue p (C.e 0 p) (C.e 0 p)) := by
  have h := congrArg (ev I p) C.algebra.lap_n
  have hF (l : Fin 4) : ev I p (C.algebra.F l 0 l 0) = C.F l 0 p l 0 :=
    congrArg (fun U : Mat => U l 0) (C.evm_F (p := p) l 0)
  simp only [C.ev_kk, frame_ev, hF, ← C.ricci_trace_F] at h
  exact h

theorem laplacian_lapse_vacuum (hv : C.metric.Vacuum) (p : M) : C.lap (Curvature.lapse I g t) p =
    Curvature.lapse I g t p * C.normSqK p := by
  rw [C.laplacian_lapse, SmoothMetric.ricciValue, hv]
  simp

section Leaf
variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
    (L : Level I J t s j)

/-- The lapse equation on a leaf with its intrinsic Laplacian. -/
theorem laplacian_lapse_leaf (p : N) : C.restrictedLaplacian L (Curvature.lapse I g t) p =
    Curvature.lapse I g t (j p) *
      (C.normSqK (j p) + C.metric.ricciValue (j p) (C.e 0 (j p)) (C.e 0 (j p))) := by
  rw [← C.lap_leaf L C.lapse_smooth, C.laplacian_lapse]

end Leaf

/-- The vacuum lapse equation on every attained fibre. By `lap_leaf` the
choice of charts on the fibre is immaterial. -/
def LapseEquation : Prop :=
  ∀ s ∈ range t, ∃ (K : Type) (_ : TopologicalSpace K)
    (J : ModelWithCorners ℝ Harmonic.X K) (_ : ChartedSpace K (Fibre t s))
    (_ : IsManifold J ∞ (Fibre t s)) (L : Level I J t s (Subtype.val : Fibre t s → M)),
    ∀ q : Fibre t s, C.restrictedLaplacian L (Curvature.lapse I g t) q =
      Curvature.lapse I g t q * C.normSqK q

theorem lapseEquation_iff : C.LapseEquation ↔
    ∀ p : M, C.lap (Curvature.lapse I g t) p = Curvature.lapse I g t p * C.normSqK p := by
  constructor
  · intro hn p
    obtain ⟨K, hK, J, hJ, hM, L, h⟩ := hn (t p) (mem_range_self p)
    exact (C.lap_leaf L C.lapse_smooth ⟨p, rfl⟩).trans (h _)
  · intro h s hs
    obtain ⟨K, hK, J, hJ, hM, L⟩ := C.levels s hs
    exact ⟨K, hK, J, hJ, hM, L, fun q => (C.lap_leaf L C.lapse_smooth q).symm.trans (h _)⟩

theorem vacuum_lapseEquation (hv : C.metric.Vacuum) : C.LapseEquation :=
  C.lapseEquation_iff.mpr (C.laplacian_lapse_vacuum hv)

/-- The commutator of the normal derivative with the leaf Laplacian. -/
theorem T_laplacian (hm : C.Momentum) (hn : C.LapseEquation) {f : M → ℝ} (hf : SmoothScalar I f)
    (p : M) : operatorComm C.T C.lap f p =
      2 * ∑ i, ∑ j, C.k i j p * C.spatialHessian f i j p +
      2 * ∑ i, C.a i p * C.d (C.T f) p i + C.normSqK p * C.T f p +
      2 * ∑ i, ∑ j, C.k i j p * C.a i p * C.d f p j := by
  have hl : C.algebra.lap (C.algebra.n : smoothAlgebra I M) =
      C.algebra.n * C.algebra.kk := ev_ext fun q => by
    rw [C.ev_lap, map_mul, C.ev_kk]
    exact C.lapseEquation_iff.mp hn q
  have h := congrArg (ev I p) (FrameAlgebra.T_lap (C.algebra_momentum hm) hl ⟨f, hf⟩)
  have hs : (C.algebra.lap (⟨f, hf⟩ : smoothAlgebra I M)).1 = C.lap f :=
    funext fun q => C.ev_lap q _
  simp only [C.ev_hessLeaf, C.ev_kk, frame_ev, hs, map_ofNat] at h
  exact h

/-- The differentiated lapse equation in vacuum. -/
theorem laplacian_T_lapse (hv : C.metric.Vacuum) (p : M) :
    C.lap (C.T (Curvature.lapse I g t)) p =
      2 * Curvature.lapse I g t p * ∑ i, ∑ j, C.k i j p * C.electric i j p +
      2 * Curvature.lapse I g t p * C.traceCubeK p -
      4 * ∑ i, ∑ j, C.k i j p * C.spatialHessian (Curvature.lapse I g t) i j p -
      2 * ∑ i, C.a i p * C.d (C.T (Curvature.lapse I g t)) p i -
      2 * Curvature.lapse I g t p * ∑ i, ∑ j, C.k i j p * C.a i p * C.a j p := by
  have h := congrArg (ev I p) (C.algebra_vacuum hv).lap_T_n
  simp only [C.ev_hessLeaf, C.ev_el, frame_ev, map_ofNat] at h
  exact h

end Setting
end Curvature.Connection
