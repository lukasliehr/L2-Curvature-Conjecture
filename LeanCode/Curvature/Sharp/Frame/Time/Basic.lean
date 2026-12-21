import Curvature.Sharp.Frame.Slab
import Curvature.Sharp.Frame.Components
import Curvature.Tensor.Vector.Basic

/-!
# Time connection on horizontal tensors

Conditions (P2) and the parallelism in (P3) of
`st:sharp-b:setting`. All requirements concern the allowed
time interval. Linearity and permutation invariance will be
consequences of the tensor rules.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Sharp.Frame

variable {K T t : ℝ} {p q p' q' : ℕ}

abbrev SlabField (p q : ℕ) := ℝ × X → Tensor X p q

def Smooth (T : ℝ) (U : SlabField p q) : Prop :=
  ∀ I J, ContDiffOn ℝ ∞ (fun z => Tensor.components basis p q (U z) (I,J))
    (Icc 0 T ×ˢ univ)

namespace SlabField

def product (U : SlabField p q) (V : SlabField p' q') : SlabField (p+p') (q+q') :=
  fun z => Tensor.product (U z) (V z)

def contract (i : Fin (p+1)) (l : Fin (q+1)) (U : SlabField (p+1) (q+1)) :
    SlabField p q := fun z => Tensor.contract i l (U z)

def vector (Y : ℝ × X → X) : SlabField 1 0 :=
  fun z => (Tensor.vectorEquiv X).symm (Y z)

def coordinate (i : Fin 2) := vector (fun _ => basis i)

def covector (i : Fin 2) : SlabField 0 1 :=
  fun _ => (Tensor.oneFormEquiv X).symm (basis.dualBasis i)

end SlabField
open SlabField

namespace Slab

def timeMetric (A : Slab K T) : SlabField 0 2 :=
  fun z => Tensor.ofBilinear ((A.P z.1).g z.2).toBilinForm

def frame (A : Slab K T) (i : Fin 2) := vector (fun z => A.e z.1 z.2 i)

end Slab

structure TimeConnection (A : Slab K T) where
  D : {p q : ℕ} → SlabField p q → SlabField p q
  regular : ∀ {p q : ℕ} {U : SlabField p q}, Smooth T U → Smooth T (D U)
  scalar : ∀ {U : SlabField 0 0}, Smooth T U → ∀ t ∈ Icc 0 T, ∀ x : X,
    HasDerivWithinAt (fun s => Tensor.scalarEquiv X (U (s,x)))
      (Tensor.scalarEquiv X (D U (t,x))) (Icc 0 T) t
  product : ∀ {p q p' q' : ℕ} {U : SlabField p q} {V : SlabField p' q'},
    Smooth T U → Smooth T V → ∀ t ∈ Icc 0 T, ∀ x : X,
    D (SlabField.product U V) (t,x) = Tensor.product (D U (t,x)) (V (t,x)) +
      Tensor.product (U (t,x)) (D V (t,x))
  contract : ∀ {p q : ℕ} {U : SlabField (p+1) (q+1)}, Smooth T U →
    ∀ (i : Fin (p+1)) (l : Fin (q+1)), ∀ t ∈ Icc 0 T, ∀ x : X,
    D (SlabField.contract i l U) (t,x) = Tensor.contract i l (D U (t,x))
  metric : ∀ t ∈ Icc 0 T, ∀ x : X, D A.timeMetric (t,x) = 0
  parallel : ∀ i, ∀ t ∈ Icc 0 T, ∀ x : X, D (A.frame i) (t,x) = 0

namespace Smooth

variable {U : SlabField p q} {V : SlabField p' q'}

theorem slice (h : Smooth T U) (ht : t ∈ Icc 0 T) : Regular (fun x => U (t,x)) := by
  intro I J
  exact contDiffOn_univ.mp ((h I J).comp (f := fun x => (t,x))
    (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht,hx⟩)

theorem add {W : SlabField p q} (h : Smooth T U) (h' : Smooth T W) : Smooth T (U + W) := by
  intro I J
  simp only [Pi.add_apply,map_add]
  exact (h I J).add (h' I J)

theorem smul (h : Smooth T U) (c : ℝ) : Smooth T (c • U) := by
  intro I J
  simp only [Pi.smul_apply,map_smul]
  exact (h I J).const_smul _

theorem product (h : Smooth T U) (h' : Smooth T V) : Smooth T (SlabField.product U V) := by
  intro I J
  obtain ⟨⟨a,b⟩,rfl⟩ := (words p p').surjective I
  obtain ⟨⟨c,d⟩,rfl⟩ := (words q q').surjective J
  exact ((h a c).mul (h' b d)).congr fun z _ => Tensor.product_components basis (U z) (V z) a b c d

theorem contract {W : SlabField (p+1) (q+1)} (h : Smooth T W)
    (i : Fin (p+1)) (l : Fin (q+1)) : Smooth T (SlabField.contract i l W) := by
  intro I J
  simp only [SlabField.contract,Tensor.contract_components]
  exact ContDiffOn.sum fun a _ => h _ _

theorem const (U : Tensor X p q) : Smooth T (fun _ => U) := fun _ _ => contDiffOn_const

theorem vector {Y : ℝ × X → X} (h : ContDiffOn ℝ ∞ Y (Icc 0 T ×ˢ univ)) :
    Smooth T (SlabField.vector Y) := by
  intro I J
  simp only [SlabField.vector,Tensor.vector_components]
  exact (basis.dualBasis (I 0)).toContinuousLinearMap.contDiff.comp_contDiffOn h

end Smooth

namespace Slab

variable (A : Slab K T)

theorem smooth_timeMetric : Smooth T A.timeMetric := by
  intro I J
  simp only [timeMetric,Tensor.components_eq_evaluate,Tensor.ofBilinear_apply]
  exact (A.metric.clm_apply contDiffOn_const).clm_apply contDiffOn_const

theorem smooth_frame (i : Fin 2) : Smooth T (A.frame i) := Smooth.vector (A.smooth i)

end Slab
end Curvature.Sharp.Frame
