import Curvature.Geometry.NormalFoliation.Connection

/-!
# Index raising and metric evolution in arbitrary spatial coordinates

For `st:geometry:normal-foliation` and `st:geometry:metric-evolution-lemma`,
the spatial basis is fixed in the coordinate model. Its Gram inverse is
the spatial block of the ambient inverse. Mixed time-space inverse
components are zero.
-/

open Filter Module Set
open scoped ContDiff Topology Matrix
noncomputable section

namespace Curvature.NormalFoliation
open Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Set (ℝ × E)} {n : ℝ × E → ℝ}
    {h : ℝ × E → Form E} {g : ℝ × E → Form (ℝ × E)} {z : ℝ × E}

def dual (b : Basis ι ℝ E) (i : ι) : Lin E ℝ := (b.coord i).toContinuousLinearMap

omit [Fintype ι] [DecidableEq ι] in
theorem dual_apply (b : Basis ι ℝ E) (i : ι) (v : E) : dual b i v = b.repr v i := rfl

omit [DecidableEq ι] in
theorem dual_decompose (b : Basis ι ℝ E) (α : Lin E ℝ) :
    α = ∑ i, α (b i) • dual b i := by
  apply ContinuousLinearMap.ext
  intro u
  rw [sum_apply]
  conv_lhs => rw [← b.sum_repr u,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul,smul_apply,smul_eq_mul,smul_eq_mul,dual_apply,mul_comm]

namespace Block
variable (B : Block U n h g)
include B

theorem cometric_symm (hz : z ∈ U) (α β : Lin E ℝ) :
    α ((h z).inverse β) = β ((h z).inverse α) :=
  (B.slice_metric z.1).cometric_symm (x := z.2) hz α β

theorem cometric_entry (hz : z ∈ U) (b : Basis ι ℝ E) (i j : ι) :
    dual b i ((h z).inverse (dual b j)) = (gram (h z) b)⁻¹ i j :=
  (B.slice_metric z.1).cometric_eq_inv_gram (x := z.2) hz b i j

theorem ambient_inverse_entries (hz : z ∈ U) (b : Basis ι ℝ E) (i j : ι) :
    let a (l : ι) := (dual b l).comp (ContinuousLinearMap.snd ℝ ℝ E)
    let dt := ContinuousLinearMap.fst ℝ ℝ E
    cometric g z (a i) (a j) = (gram (h z) b)⁻¹ i j ∧
    cometric g z (a i) dt = 0 ∧ cometric g z dt (a j) = 0 ∧
    cometric g z dt dt = (-(n z)^2)⁻¹ := by
  dsimp only [cometric]
  rw [B.inverse_space hz,B.inverse_time hz]
  refine ⟨B.cometric_entry hz b i j,?_,rfl,?_⟩
  · change dual b i ((-(n z)^2)⁻¹ • (0:E)) = 0
    rw [smul_zero,map_zero]
  · exact mul_one _

theorem smooth_inverse_entry (b : Basis ι ℝ E) (i j : ι) :
    ContDiffOn ℝ ∞ (fun z => (gram (h z) b)⁻¹ i j) U :=
  ((dual b i).contDiff.comp_contDiffOn (B.inverse_smooth.clm_apply
    (contDiffOn_const (c := dual b j)))).congr (fun _ hz => (B.cometric_entry hz b i j).symm)

theorem inverse_coordinate (hz : z ∈ U) (b : Basis ι ℝ E) (i : ι) (α : Lin E ℝ) :
    b.repr ((h z).inverse α) i = ∑ a, (gram (h z) b)⁻¹ i a * α (b a) := by
  have he := (B.slice_metric z.1).coord_inverse_gram (x := z.2) hz b ((h z).inverse α) i
  change _ = ∑ a, (gram (h z) b)⁻¹ i a * h z ((h z).inverse α) (b a) at he
  rwa [(B.spatial_invertible hz).self_apply_inverse] at he

theorem shape_coordinate (hz : z ∈ U) (b : Basis ι ℝ E) (i : ι) (v : E) :
    b.repr (shape h (k n g) z v) i =
      ∑ a, (gram (h z) b)⁻¹ i a * k n g z (b a) v := by
  rw [shape,ContinuousLinearMap.comp_apply,B.inverse_coordinate hz]
  exact Finset.sum_congr rfl fun _ _ => by rw [B.k_symm hz v]

theorem grad_coordinate (hz : z ∈ U) (b : Basis ι ℝ E) (i : ι) (f : ℝ × E → ℝ) :
    b.repr (grad h f z) i =
      ∑ a, (gram (h z) b)⁻¹ i a * fderiv ℝ f z (space (b a)) :=
  B.inverse_coordinate hz b i (spatialD f z)

theorem raised_coordinates (hz : z ∈ U) (b : Basis ι ℝ E) (i j : ι)
    (K : ℝ × E → Form E) :
    raised h K z (dual b i) (dual b j) =
      ∑ a, ∑ c, (gram (h z) b)⁻¹ i a * (gram (h z) b)⁻¹ j c * K z (b a) (b c) := by
  have he (l a : ι) : b.repr ((h z).inverse (dual b l)) a = (gram (h z) b)⁻¹ l a :=
    (B.cometric_entry hz b a l).trans ((B.slice_metric z.1).inverse_gram_symm
      (x := z.2) hz b a l)
  rw [raised]
  conv_lhs =>
    rw [← b.sum_repr ((h z).inverse (dual b i)), ← b.sum_repr ((h z).inverse (dual b j))]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,he,Finset.mul_sum,mul_assoc]

  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [FiniteDimensional ℝ E] in
theorem metric_evolution_entries (hz : z ∈ U) (b : Basis ι ℝ E) (i j : ι) :
    fderiv ℝ (fun y => gram (h y) b i j) z (time E) =
      -2 * n z * k n g z (b i) (b j) := by
  simp only [gram_apply]
  rw [form_derivative (B.dh hz),B.metric_evolution hz]

theorem inverse_evolution_entries (hz : z ∈ U) (b : Basis ι ℝ E) (i j : ι) :
    fderiv ℝ (fun y => (gram (h y) b)⁻¹ i j) z (time E) =
      2 * n z * raised h (k n g) z (dual b i) (dual b j) := by
  have he : (fun y => (gram (h y) b)⁻¹ i j) =ᶠ[𝓝 z]
      fun y => dual b i ((h y).inverse (dual b j)) :=
    mem_of_superset (B.isOpen.mem_nhds hz) fun y hy => (B.cometric_entry hy b i j).symm
  rw [he.fderiv_eq,B.inverse_evolution hz]

theorem square_coordinates (hz : z ∈ U) (b : Basis ι ℝ E) (u v : E) :
    square h (k n g) z u v =
      ∑ a, k n g z u (b a) * ∑ j, (gram (h z) b)⁻¹ a j * k n g z (b j) v := by
  simp_rw [← B.shape_coordinate hz]
  rw [square_apply]
  conv_lhs => rw [← b.sum_repr (shape h (k n g) z v),map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,smul_eq_mul,mul_comm]

theorem mean_coordinates (hz : z ∈ U) (b : Basis ι ℝ E) (K : ℝ × E → Form E) :
    mean h K z = ∑ i, ∑ j, (gram (h z) b)⁻¹ i j * K z (b i) (b j) := by
  rw [mean,traceL_eq_sum _ b]
  exact Finset.sum_congr rfl fun i _ => B.inverse_coordinate hz b i (K z (b i))

theorem normSq_coordinates (hz : z ∈ U) (b : Basis ι ℝ E) :
    normSq h (k n g) z =
      ∑ i, ∑ j, k n g z (b i) (b j) * raised h (k n g) z (dual b i) (dual b j) := by
  rw [normSq, traceL_eq_sum _ b]
  refine Finset.sum_congr rfl fun i _ => ?_
  change dual b i ((h z).inverse (k n g z ((h z).inverse (k n g z (b i))))) = _
  rw [B.cometric_symm hz,B.k_symm hz]
  conv_lhs =>
    rw [dual_decompose b (k n g z (b i)),map_sum,map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,map_smul,smul_eq_mul,raised]

end Block
end Curvature.NormalFoliation
