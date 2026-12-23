import Curvature.Connection.Temporal.SlabFrame
import Curvature.Terminal.FrameCover.Local
import Curvature.Terminal.TemporalInput.Classes

/-!
# Temporal input norms on one Fermi interval

Lemma `st:fd198-1:temporal-input`. Over a normal product write an adapted orthonormal frame as
`E = F exp φ` with a Fermi frame F and a skew logarithm φ. The boost entries of the lowered temporal
connection are `∓n⁻¹E_j(n)` and its spatial block is `n⁻¹L(φ)φ̇`, `L(z)Y = exp(-z) d exp(z)Y`. The
given paths of n, E and φ therefore put `A₀` and `∂_tA₀` into `L⁶(dx)`, continuously in time, with
gradients in every `H^m(dx)`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal

open Bel (ChartPoint)
open Connection (lower)
open Connection.Fermi (ProductPaths RotatedFrame fermi_paths)
open Connection.Temporal (SlabFrame shapeTrace)
open Coulomb (Mat₃ Skew₃ frameArray slab_comp slab_const slab_pair)
open Coulomb.Leaf (Fermi fermi_lift lift)
open Coulomb.Window (BoundedPath LebesguePath SobolevPath)
open Elliptic.Gauge (M M_smooth hasFDerivAt_exponential matrix_exp_neg_mul transpose_exponential)
open Harmonic (X)
open LowReference (ClassB ClassC ClassH spacePartial timeDerivative)
open NormedSpace (exp)
open Optical
open Optical.Lapse (Framed slab)
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Sobolev (axis classicalGradient)

section Entries

variable {J : Time.Domain} (P : SlabMetric J) (E : Fin 3 → Event → X)

/-- The frame `(T,E₁,E₂,E₃)` in the coordinates of a normal product. -/
def adaptedField (β : Fin 4) (z : Event) : Event :=
  Fin.cons (α := fun _ => Event) (P.T z) (fun j => ((0:ℝ),E j z)) β

/-- The lowered entry `(A₀)_{αβ} = 𝐠(𝐃_T e_β,e_α)` of the temporal connection. -/
def temporalEntry (α β : Fin 4) (z : Event) : ℝ :=
  P.metric z (P.cov (adaptedField P E β) z (P.T z)) (adaptedField P E α z)

/-- The array of all lowered entries of the temporal connection. -/
def temporalArray (z : Event) : EuclideanSpace ℝ (Fin 4 × Fin 4) :=
  WithLp.toLp 2 fun k => temporalEntry P E k.1 k.2 z

/-- The hypotheses of `st:fd198-1:temporal-input` over the closed interval `[s,b]`. -/
structure TemporalInput (s b : ℝ) (F : Fin 3 → Event → X) (φ : Event → Mat₃) : Prop where
  lt : s < b
  carrier : J.carrier = Icc s b
  lapse : ∀ m, BoundedPath s b ⊤ m fun t (x : X) => P.n (t,x)
  reciprocal : ∀ m, BoundedPath s b ⊤ m fun t (x : X) => (P.n (t,x))⁻¹
  frame : ∀ m, BoundedPath s b ⊤ m fun t (x : X) => frameArray fun i => E i (t,x)
  lapse_gradient : ∀ m, SobolevPath s b ⊤ m fun t => classicalGradient fun x : X => P.n (t,x)
  smooth_fermi : ∀ i, Slab.Smooth J.carrier (F i)
  orthonormal : ∀ p ∈ P.slab, ∀ i j, P.h p (F i p) (F j p) = if i = j then 1 else 0
  fermi : ∀ i, Fermi P (lift (F i))
  skew : ∀ p ∈ P.slab, φ p ∈ Skew₃
  rotation : ∀ p ∈ P.slab, ∀ j, E j p = ∑ i, exp (φ p) i j • F i p
  angle_six : LebesguePath 6 s b ⊤ fun t (x : X) => φ (t,x)
  angle : ∀ m, BoundedPath s b ⊤ m fun t (x : X) => φ (t,x)
  angle_gradient : ∀ m, SobolevPath s b ⊤ m fun t => classicalGradient fun x : X => φ (t,x)

variable {P E} {z : Event}

theorem adapted_smooth (hE : ∀ i, Slab.Smooth J.carrier (E i)) (β : Fin 4) :
    Slab.Smooth J.carrier (adaptedField P E β) :=
  Fin.cases P.T_slab (fun j => slab_pair (slab_const 0) (hE j)) β

/-! ### The entries in the frame -/

theorem temporal_zero (hz : z ∈ P.slab) : temporalEntry P E 0 0 z = 0 := by
  have hn := (P.n_pos hz).ne'
  change P.metric z (P.cov P.T z (P.T z)) (P.T z) = 0
  rw [P.cov_apply,map_add,_root_.add_apply,P.T_deriv hz,P.Γ_apply hz,P.metric_apply]
  simp only [SlabMetric.T,map_zero,mul_zero,add_zero,sub_zero,zero_sub]
  field_simp
  ring

theorem temporal_left (hz : z ∈ P.slab) (j : Fin 3) :
    temporalEntry P E j.succ 0 z = (P.n z)⁻¹ * P.dn z (0,E j z) := by
  change P.metric z (P.cov P.T z (P.T z)) (0,E j z) = _
  rw [P.shape_pair hz]
  simp only [SlabMetric.T,map_zero,_root_.zero_apply,mul_zero,zero_add]
  ring

theorem temporal_right (hE : ∀ i, Slab.Smooth J.carrier (E i)) (hz : z ∈ P.slab) (j : Fin 3) :
    temporalEntry P E 0 j.succ z = -((P.n z)⁻¹ * P.dn z (0,E j z)) := by
  change P.metric z (P.cov (fun q => ((0:ℝ),E j q)) z (P.T z)) (P.T z) = _
  rw [P.field_pair hz (hE j)]
  simp only [SlabMetric.T,map_zero,mul_zero,zero_add,zero_sub]
  ring

end Entries

section Block

variable {J : Time.Domain} {P : SlabMetric J} {E F : Fin 3 → Event → X} {φ : Event → Mat₃}
    {s b : ℝ} (h : TemporalInput P E s b F φ)
include h

theorem TemporalInput.angleB : ClassB s b φ := classB_of_paths h.lt h.angle h.angle_gradient

theorem TemporalInput.lapseB : ClassB s b P.n := classB_of_paths h.lt h.lapse h.lapse_gradient

theorem TemporalInput.mem {z : Event} : z ∈ P.slab ↔ z ∈ LowReference.window s b := by
  rw [SlabMetric.slab,h.carrier]
  exact Iff.rfl

theorem TemporalInput.reciprocalB : ClassB s b fun z => (P.n z)⁻¹ :=
  ClassB.reciprocal (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ) (c := 1) h.lapseB
    (.of_paths h.lt h.reciprocal)
    (fun _ hz => mul_inv_cancel₀ (P.n_pos (h.mem.mpr hz)).ne')
    fun _ hz w => inv_mul_cancel_left₀ (P.n_pos (h.mem.mpr hz)).ne' w

theorem TemporalInput.frame_entry (j a : Fin 3) : ClassC s b fun z => E j z a :=
  (ClassC.of_paths (f := fun z => frameArray fun i => E i z) h.lt h.frame).linear
    (Matrix.entryLinearMap ℝ ℝ a j : Mat₃ →ₗ[ℝ] ℝ).toContinuousLinearMap

theorem TemporalInput.smooth_frame (j : Fin 3) : Slab.Smooth J.carrier (E j) := by
  have hφ : Slab.Smooth J.carrier φ := by
    rw [h.carrier]
    exact Connection.Temporal.slab_chart.mpr h.angleB.bounded.smooth
  have hs := slab_comp (slab_pair hφ (Coulomb.slab_pi h.smooth_fermi))
    (a := fun p : Mat₃ × (Fin 3 → X) => ∑ i, exp p.1 i j • p.2 i)
    (ContDiff.sum fun i _ =>
      ((Matrix.entryLinearMap ℝ ℝ i j : Mat₃ →ₗ[ℝ] ℝ).toContinuousLinearMap.contDiff.comp
      (Elliptic.Gauge.exp_smooth.comp contDiff_fst)).smul
        ((contDiff_apply ℝ X i).comp contDiff_snd))
  exact (Connection.Temporal.slab_chart.mpr
    ((Connection.Temporal.slab_chart.mp hs).congr fun z hz => h.rotation z hz j))

/-- The ordered spatial block is `n⁻¹L(φ)φ̇`. -/
theorem TemporalInput.block {z : Event} (hz : z ∈ P.slab) (l i : Fin 3) :
    temporalEntry P E l.succ i.succ z =
      ((P.n z)⁻¹ • M (φ z) (timeDerivative s b φ z)) l i := by
  obtain ⟨t,x⟩ := z
  have ht : t ∈ Icc s b := (h.mem.mp hz).1
  let r : J := ⟨t,hz.1⟩
  have hn := (P.n_pos hz).ne'
  let O := exp (φ (t,x))
  let Y := M (φ (t,x)) (timeDerivative s b φ (t,x))
  let F' (k : Fin 3) : X := derivWithin (fun u : ℝ => F k (u,x)) J.carrier t
  have hO : HasDerivWithinAt (fun u : ℝ => exp (φ (u,x))) (O * Y) (Icc s b) t :=
    HasFDerivAt.comp_hasDerivWithinAt (f := fun u : ℝ => φ (u,x)) t
      (hasFDerivAt_exponential (φ (t,x)))
      (LowReference.time_derivative h.lt h.angleB.bounded.smooth ht x)
  have hF (k : Fin 3) : HasDerivWithinAt (fun u : ℝ => F k (u,x)) (F' k) (Icc s b) t := by
    have hd := SlabMetric.time_derivative (h.smooth_fermi k) hz
    have he := hd.derivWithin (h.carrier ▸ uniqueDiffOn_Icc h.lt t ht)
    rw [← h.carrier]
    exact hd.congr_deriv he.symm
  have hk (k : Fin 3) (w : X) : P.h (t,x) (F' k) w =
      -(1/2:ℝ) * P.dh (t,x) (1,0) (F k (t,x)) w := by
    have hf := (fermi_lift P (h.smooth_fermi k)).mp (h.fermi k) r x
    have hB := Coulomb.Leaf.B_pair P r x (F k (t,x)) w
    rw [Coulomb.Leaf.second_eq] at hB
    refine (congrArg (fun v : X => P.h (t,x) v w) hf).trans (hB.trans ?_)
    change P.n (t,x) * -(1/2 * (P.n (t,x))⁻¹ * P.dh (t,x) (1,0) (F k (t,x)) w) = _
    field_simp
  have hE : HasDerivWithinAt (fun u : ℝ => E i (u,x))
      (∑ k, (O k i • F' k + (O * Y) k i • F k (t,x))) (Icc s b) t := by
    have hs := HasDerivWithinAt.fun_sum (u := Finset.univ) fun k _ =>
      ((((Matrix.entryLinearMap ℝ ℝ k i : Mat₃ →ₗ[ℝ] ℝ).toContinuousLinearMap.hasFDerivAt
        (x := O)).comp_hasDerivWithinAt t hO).smul (hF k))
    exact hs.congr (fun u hu => h.rotation (u,x) (h.mem.mpr ⟨hu,mem_univ x⟩) i)
      (h.rotation (t,x) hz i)
  have hd : fderivWithin ℝ (E i) P.slab (t,x) (1,0) =
      ∑ k, (O k i • F' k + (O * Y) k i • F k (t,x)) := by
    rw [← Coulomb.Leaf.time_deriv P r x (h.smooth_frame i)]
    change derivWithin _ J.carrier t = _
    rw [h.carrier]
    exact hE.derivWithin (uniqueDiffOn_Icc h.lt t ht)
  have ho (k : Fin 3) : P.h (t,x) (F k (t,x)) (E l (t,x)) = O k l := by
    rw [h.rotation (t,x) hz l,map_sum]
    simp only [map_smul,h.orthonormal (t,x) hz,smul_eq_mul,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rfl
  have hs : P.h (t,x) (fderivWithin ℝ (E i) P.slab (t,x) (1,0)) (E l (t,x)) +
      1/2 * P.dh (t,x) (1,0) (E i (t,x)) (E l (t,x)) = (O.transpose * (O * Y)) l i := by
    have hi : P.dh (t,x) (1,0) (E i (t,x)) (E l (t,x)) =
        ∑ k, O k i * P.dh (t,x) (1,0) (F k (t,x)) (E l (t,x)) := by
      rw [h.rotation (t,x) hz i]
      simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
      rfl
    rw [hd,hi,Matrix.mul_apply]
    simp only [map_sum,map_add,map_smul,_root_.sum_apply,_root_.add_apply,_root_.smul_apply,
      smul_eq_mul,hk,ho]
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.transpose_apply]
    ring
  have hc : O.transpose * (O * Y) = Y := by
    rw [← mul_assoc,transpose_exponential (h.skew _ hz),matrix_exp_neg_mul,one_mul]
  rw [hc] at hs
  change P.metric (t,x) (P.cov (fun q => ((0:ℝ),E i q)) (t,x) (P.T (t,x))) (0,E l (t,x)) =
    (P.n (t,x))⁻¹ * Y l i
  rw [P.field_pair hz (h.smooth_frame i),← hs]
  simp only [mul_zero,sub_zero]
  ring

/-! ### The norms -/

/-- The boost entry `a_j = n⁻¹E_j(n)` is a smooth path in every `H^m`. -/
theorem TemporalInput.boost (j : Fin 3) :
    ClassH s b fun z => (P.n z)⁻¹ * P.dn z (0,E j z) := by
  have hs := ClassH.sum Finset.univ fun a (_ : a ∈ Finset.univ) =>
    ClassH.apply₂ (ContinuousLinearMap.mul ℝ ℝ) (h.reciprocalB.bounded.apply₂
      (ContinuousLinearMap.mul ℝ ℝ) (h.frame_entry j a)) (h.lapseB.partialH a)
  refine hs.congr fun z hz => ?_
  have hd := SlabMetric.space_derivative P.smooth_n (h.mem.mpr hz) (E j z)
  change (P.n z)⁻¹ * P.dn z (0,E j z) = ∑ a, (P.n z)⁻¹ * E j z a * spacePartial a P.n z
  rw [show P.dn z (0,E j z) = _ from hd.symm]
  conv_lhs => rw [← Sobolev.sum_coord_axis (E j z)]
  rw [map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul,smul_eq_mul,mul_assoc]
  rfl

/-- The spatial block with its time derivatives of φ as factors in `L⁶`. -/
theorem TemporalInput.blockSix :
    SixClass s b fun z => (P.n z)⁻¹ • M (φ z) (timeDerivative s b φ z) := by
  have hφ : SixClass s b φ := ⟨h.angleB,h.angle_six⟩
  have hR (c d : Fin 3) : ClassB s b fun z => (P.n z)⁻¹ • M (φ z) (Matrix.single c d 1) :=
    h.reciprocalB.apply₂ (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Mat₃ →L[ℝ] Mat₃)
      (classB_comp h.lt (Ψ := fun y : Mat₃ => M y (Matrix.single c d (1:ℝ)))
        (M_smooth.clm_apply contDiff_const) h.angleB)
  have hs := SixClass.sum Finset.univ fun c (_ : c ∈ (Finset.univ : Finset (Fin 3))) =>
    SixClass.sum Finset.univ fun d (_ : d ∈ (Finset.univ : Finset (Fin 3))) =>
      ((hφ.time h.lt).linear
        (Matrix.entryLinearMap ℝ ℝ c d : Mat₃ →ₗ[ℝ] ℝ).toContinuousLinearMap).apply₂
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Mat₃ →L[ℝ] Mat₃).flip (hR c d)
  refine hs.congr fun z _ => ?_
  let Y := timeDerivative s b φ z
  have hY : Y = ∑ c, ∑ d, Y c d • Matrix.single c d (1:ℝ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
    simp only [Matrix.smul_single,smul_eq_mul,mul_one]
  change (P.n z)⁻¹ • M (φ z) Y = ∑ c, ∑ d, Y c d • (P.n z)⁻¹ • M (φ z) (Matrix.single c d 1)
  conv_lhs => rw [hY]
  simp only [map_sum,map_smul,Finset.smul_sum]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => smul_comm _ _ _

/-- All lowered entries of `A₀` are smooth paths in `L⁶` with gradients in every `H^m`. -/
theorem TemporalInput.entry (α β : Fin 4) : SixClass s b (temporalEntry P E α β) := by
  have hz {z : Event} (hz : z ∈ LowReference.window s b) := h.mem.mpr hz
  refine Fin.cases (Fin.cases ?_ (fun j => ?_) β) (fun l => Fin.cases ?_ (fun i => ?_) β) α
  · exact SixClass.zero.congr fun z hz' => temporal_zero (hz hz')
  · exact ((SixClass.of_square h.lt (h.boost j)).linear (-ContinuousLinearMap.id ℝ ℝ)).congr
      fun z hz' => temporal_right h.smooth_frame (hz hz') j
  · exact (SixClass.of_square h.lt (h.boost l)).congr fun z hz' => temporal_left (hz hz') l
  · exact (h.blockSix.linear
      (Matrix.entryLinearMap ℝ ℝ l i : Mat₃ →ₗ[ℝ] ℝ).toContinuousLinearMap).congr
        fun z hz' => h.block (hz hz') l i

theorem TemporalInput.array : SixClass s b (temporalArray P E) :=
  .array fun k => h.entry k.1 k.2

end Block

/-- A framed interval over a normal product with its coefficient paths has these norms. -/
theorem TemporalInput.of_rotated {J : Time.Domain} {P : SlabMetric J} {E F : Fin 3 → Event → X}
    {φ : Event → Mat₃} {s b l c : ℝ} (h : ProductPaths P s b l c) (hF : RotatedFrame P s b F φ E) :
    TemporalInput P E s b F φ where
  lt := h.lt
  carrier := h.carrier
  lapse := h.bounded_lapse
  reciprocal := h.bounded_reciprocal
  frame := hF.rotated_bounded h
  lapse_gradient := h.lapse_path
  smooth_fermi := hF.smooth_frame
  orthonormal p hp := (fermi_paths h hF).2.2.2.2 p.1 (h.carrier ▸ hp.1) p.2
  fermi := hF.fermi
  skew := hF.skew
  rotation := hF.rotation
  angle_six := hF.angle_elliptic.six
  angle := hF.angle_bounded h
  angle_gradient := hF.angle_path

/-- **Lemma** `st:fd198-1:temporal-input`. Over a compact interval of positive length in a normal
product let `n, n⁻¹, E` be smooth paths in every `C_b^m` and `D_xn` a smooth path in every `H^m`.
Let the frame be `E = F exp φ` with an orthonormal Fermi frame F and a skew logarithm φ, which is a
smooth path in `L⁶` and in every `C_b^m` with `D_xφ` a smooth path in every `H^m`. Then the lowered
temporal connection `A₀` and `∂_tA₀` are continuous in `L⁶`, and `D_xA₀, D_x∂_tA₀` are continuous in
every `H^m`. The time derivative is taken within the interval. -/
theorem temporal_input {J : Time.Domain} {P : SlabMetric J} {E F : Fin 3 → Event → X}
    {φ : Event → Mat₃} {s b : ℝ} (h : TemporalInput P E s b F φ) :
    let A₀ := temporalArray P E
    let A₁ := timeDerivative s b A₀
    LebesguePath 6 s b 0 (fun t (x : X) => A₀ (t,x)) ∧
      LebesguePath 6 s b 0 (fun t (x : X) => A₁ (t,x)) ∧
      ∀ m : ℕ, SobolevPath s b 0 m (fun t => classicalGradient fun x : X => A₀ (t,x)) ∧
        SobolevPath s b 0 m (fun t => classicalGradient fun x : X => A₁ (t,x)) :=
  ⟨h.array.continuous.1,(h.array.time h.lt).continuous.1,fun m =>
    ⟨h.array.continuous.2 m,(h.array.time h.lt).continuous.2 m⟩⟩

/-! ### The other forms of the entries -/

section Forms

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {J : Time.Domain} {P : SlabMetric J} {E : Fin 3 → Event → X}

/-- The entries over a closed subinterval are those of the whole product. -/
theorem temporal_narrow {s b : ℝ} (hsb : s < b) (hs : Icc s b ⊆ J.carrier)
    (hE : ∀ i, Slab.Smooth J.carrier (E i)) (α β : Fin 4) :
    EqOn (temporalEntry (narrow P hsb hs) E α β) (temporalEntry P E α β)
      (LowReference.window s b) := fun z hz => by
  let Q := narrow P hsb hs
  have h₁ := FrameCover.fderiv_shorter (P := P) (Q := Q) hs (adapted_smooth (P := P) hE β) hz
  have h₂ := FrameCover.fderiv_shorter (P := P) (Q := Q) hs P.smooth_metric_ext hz
  have hc : Q.cov (adaptedField P E β) z = P.cov (adaptedField P E β) z := by
    rw [SlabMetric.cov,SlabMetric.cov,SlabMetric.Γ,SlabMetric.Γ]
    change fderivWithin ℝ (adaptedField P E β) Q.slab z + ((ContinuousLinearMap.compL ℝ Event
      (Event →L[ℝ] ℝ) Event (P.metric z).inverse).comp
        (Chart.koszul (fderivWithin ℝ P.metric Q.slab z))).flip (adaptedField P E β z) = _
    rw [h₁,h₂]
  exact congrArg (fun L : Event →L[ℝ] Event => P.metric z (L (P.T z)) (adaptedField P E α z)) hc

/-- The entries in the connection setting of the adapted frame. -/
theorem temporal_setting (h : SlabFrame P E) (hm : ∀ p ∈ P.slab, shapeTrace P p = 0) (q : J × X)
    (α β : Fin 4) : lower ((h.setting hm).A 0 q) α β = temporalEntry P E α β (incl q) := by
  have he (β : Fin 4) : ∀ q, dι q ((h.setting hm).e β q) = adaptedField P E β (incl q) :=
    Fin.cases (fun q => (congrArg (dι q) (h.basis_zero q)).trans (P.normal_eq q))
      (fun i q => (congrArg (dι q) (h.basis_succ q i)).trans (Coulomb.Leaf.dι_lift (E i) q)) β
  refine ((h.setting hm).lower_Aform q _ α β).trans ?_
  refine (SlabMetric.field_apply _ _).trans ?_
  rw [he α q,SlabMetric.connection (adapted_smooth h.smooth β) (he β),he 0 q]
  rfl

/-- The entries of a framed product. -/
theorem temporal_framed {S : ℝ} (B : Framed S) (α β : Fin 4) :
    EqOn (temporalEntry B.slabMetric (spatialFrame B) α β) (B.conn 0 α β) (slab S) :=
  fun z hz => by
  have h (β : Fin 4) : EqOn (adaptedField B.slabMetric (spatialFrame B) β) (B.e β) (slab S) :=
    Fin.cases (fun w hw => (B.adapted w hw).symm)
      (fun j w hw => Prod.ext (B.spatial_time hw j).symm rfl) β
  let e := adaptedField B.slabMetric (spatialFrame B)
  refine Eq.trans ?_ (B.conn_eq hz 0 α β).symm
  change B.metric z ((fderivWithin ℝ (e β) (slab S) z + (B.Γ z).flip (e β z)) (e 0 z)) (e α z) = _
  rw [fderivWithin_congr (h β) (h β hz),show e β z = _ from h β hz,show e α z = _ from h α hz,
    show e 0 z = _ from h 0 hz]
  rfl

end Forms
end Curvature.Terminal
