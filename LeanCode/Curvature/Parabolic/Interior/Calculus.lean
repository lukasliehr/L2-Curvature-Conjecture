import Curvature.Parabolic.Interior.Basic

/-!
# Differentiating spatial pairs

The first slot of the spatial second derivative differentiates
the second slot. Both cross terms in the pairing rule are retained.
The operator is in nondivergence form, so no derivatives of its
coefficients occur.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Parabolic.Interior

open Graph (Plane)
open Sobolev (Gradient axis)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set Event} {x : Event} {P Y : Event → E} {u v : Event → ℝ}
    (A : Event → RicciCoordinates.Mat 2) (V : Event → Plane)

theorem slice_diff (hp : DifferentiableAt ℝ P x) :
    DifferentiableAt ℝ (fun y => P (x.1,y)) x.2 :=
  (hp.hasFDerivAt.comp x.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) x.1 x.2)).differentiableAt

theorem D_column (hp : DifferentiableAt ℝ (D P) x) (j : Fin 2) :
    DifferentiableAt ℝ (fun z => D P z j) x :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) j).differentiableAt.comp x hp

theorem DD_column (hp : DifferentiableAt ℝ (D P) x) (i j : Fin 2) :
    D (fun z => D P z j) x i = D (D P) x i j := by
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) j
  exact DFunLike.congr_fun (L.hasFDerivAt.comp x.2 (slice_diff hp).hasFDerivAt).fderiv (axis i)

theorem D_pair (hp : DifferentiableAt ℝ P x) (hy : DifferentiableAt ℝ Y x) (i : Fin 2) :
    D (fun z => ⟪P z,Y z⟫) x i = ⟪P x,D Y x i⟫ + ⟪D P x i,Y x⟫ :=
  fderiv_inner_apply ℝ (slice_diff hp) (slice_diff hy) (axis i)

theorem D_add (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : Fin 2) :
    D (fun z => u z + v z) x i = D u x i + D v x i :=
  DFunLike.congr_fun ((slice_diff hu).hasFDerivAt.add (slice_diff hv).hasFDerivAt).fderiv _

theorem D_sub (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : Fin 2) :
    D (fun z => u z - v z) x i = D u x i - D v x i :=
  DFunLike.congr_fun ((slice_diff hu).hasFDerivAt.sub (slice_diff hv).hasFDerivAt).fderiv _

theorem DD_pair (ho : IsOpen U) (hp : ContDiffOn ℝ ∞ P U) (hy : ContDiffOn ℝ ∞ Y U)
    (hx : x ∈ U) (i j : Fin 2) :
    D (D (fun z => ⟪P z,Y z⟫)) x i j =
      (⟪P x,D (D Y) x i j⟫ + ⟪D P x i,D Y x j⟫) +
      (⟪D P x j,D Y x i⟫ + ⟪D (D P) x i j,Y x⟫) := by
  have hp' := (hp.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have hy' := (hy.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have hP := ((D_smooth ho hp).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have hY := ((D_smooth ho hy).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have hB := ((D_smooth ho (hp.inner ℝ hy)).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have he : (fun z => D (fun y => ⟪P y,Y y⟫) z j) =ᶠ[𝓝 x]
      fun z => ⟪P z,D Y z j⟫ + ⟪D P z j,Y z⟫ :=
    (ho.eventually_mem hx).mono fun _ hz => D_pair
      ((hp.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp))
      ((hy.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)) j
  have ha := hp'.inner ℝ (D_column hY j)
  have hb := (D_column hP j).inner ℝ hy'
  rw [← DD_column hB,D_eq (D_column hB j),he.fderiv_eq,← D_eq (ha.fun_add hb),
    D_add ha hb,D_pair hp' (D_column hY j),D_pair (D_column hP j) hy',
    DD_column hY,DD_column hP]

theorem L_pair (ho : IsOpen U) (hp : ContDiffOn ℝ ∞ P U) (hy : ContDiffOn ℝ ∞ Y U)
    (hx : x ∈ U) :
    L A V (fun z => ⟪P z,Y z⟫) x =
      ⟪P x,L A V Y x⟫ + ⟪L A V P x,Y x⟫ -
      ∑ i, ∑ j, A x i j * (⟪D P x i,D Y x j⟫ + ⟪D P x j,D Y x i⟫) := by
  have hp' := (hp.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have hy' := (hy.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  simp only [L,dt,fderiv_inner_apply ℝ hp' hy',DD_pair ho hp hy hx,D_pair hp' hy',
    inner_sub_left,inner_sub_right,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    smul_eq_mul,mul_add,Finset.sum_add_distrib]
  abel

theorem L_mul (ho : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U)
    (hx : x ∈ U) :
    L A V (fun z => u z * v z) x = u x * L A V v x + L A V u x * v x -
      ∑ i, ∑ j, A x i j * (D u x i * D v x j + D u x j * D v x i) := by
  simpa only [Real.inner_apply,star_trivial,mul_comm] using L_pair A V ho hu hv hx

theorem D_const (c : ℝ) : D (fun _ => c) = 0 := by
  funext x
  apply PiLp.ext
  intro i
  simp [D_apply]

theorem L_const (c : ℝ) : L A V (fun _ => c) x = 0 := by
  have hz : D (0 : Event → Plane) = 0 := by
    funext y
    apply PiLp.ext
    intro i
    simp [D_apply]
  simp [L,dt,D_const,hz]

theorem L_sub (ho : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U)
    (hx : x ∈ U) :
    L A V (fun z => u z - v z) x = L A V u x - L A V v x := by
  have hu' := (hu.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have hv' := (hv.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have huD := ((D_smooth ho hu).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have hvD := ((D_smooth ho hv).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have hD := ((D_smooth ho (hu.sub hv)).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have he : D (fun z => u z - v z) =ᶠ[𝓝 x] D u - D v :=
    (ho.eventually_mem hx).mono fun _ hz => PiLp.ext fun i => D_sub
      ((hu.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp))
      ((hv.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)) i
  have hh (i j) : D (D (fun z => u z - v z)) x i j = D (D u) x i j - D (D v) x i j := by
    rw [D_eq hD,he.fderiv_eq,fderiv_sub huD hvD,D_eq huD,D_eq hvD]
    rfl
  simp only [L,dt,fderiv_fun_sub hu' hv',_root_.sub_apply,hh,D_sub hu' hv',
    smul_sub,Finset.sum_sub_distrib]
  abel

end Curvature.Parabolic.Interior
