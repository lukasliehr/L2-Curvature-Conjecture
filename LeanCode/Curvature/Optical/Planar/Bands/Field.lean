import Curvature.Optical.Planar.Bands.Heat

/-!
# Measurable heat outputs for horizontal fields

Use the joint Borel version at all times. The area pivot replaces a
non-square-integrable slice by zero. The guard on the mixed norm
will check the almost-everywhere condition separately.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Optical.Planar.Bands
open Sharp.Frame (Leaf Slab SlabField)
open Sharp.Frame.Slab (field)
open Sharp.Interface (dt)
open Heat.Parameter (Time completed Lists)
open Heat (Profiles)

variable {T K : ℝ} {a b : ℕ} (p : Profiles) (A : Slab K T)
    {F G : SlabField a b}

def MeasurableField (T : ℝ) (F : SlabField a b) := Sharp.Interface.Lebesgue (field (T := T) F)

def Admissible (F : SlabField a b) : Prop :=
  ∀ᵐ t ∂dt T, Sharp.Interface.admissible A.leaves (field F) t

open scoped Classical in
def chosen (T : ℝ) (F : SlabField a b) : Sharp.Interface.Field T a b :=
  if h : MeasurableField T F then Sharp.Interface.version (field F) h else field F

theorem chosen_borel (h : MeasurableField T F) : Sharp.Interface.Borel (chosen T F) := by
  rw [chosen,dif_pos h]
  exact Sharp.Interface.version_borel h

theorem chosen_ae (F : SlabField a b) :
    field F =ᵐ[Sharp.Interface.measure T] chosen T F := by
  unfold chosen
  split
  · exact Sharp.Interface.version_ae _
  · exact .rfl

def sample (F : SlabField a b) (t : Time T) : (A.leaves t).Pivot (a+b) :=
  Sharp.Interface.input A.leaves (chosen T F) t

theorem sample_eq (F : SlabField a b) :
    ∀ᵐ t ∂dt T, sample A F t = Sharp.Interface.input A.leaves (field F) t :=
  (Sharp.Interface.independent A.leaves (chosen_ae F)).mono fun _ h => h.2.2.2.symm

theorem sample_zero (F : SlabField a b) {t : Time T}
    (h : ¬Sharp.Interface.admissible A.leaves (chosen T F) t) : sample A F t = 0 :=
  Sharp.Interface.input_zero A.leaves _ h

theorem sample_congr (he : field F =ᵐ[Sharp.Interface.measure T] field G) :
    ∀ᵐ t ∂dt T, sample A F t = sample A G t :=
  (Sharp.Interface.independent A.leaves ((chosen_ae F).symm.trans (he.trans (chosen_ae G)))).mono
    fun _ h => h.2.2.2

theorem admissible_congr (he : field F =ᵐ[Sharp.Interface.measure T] field G) :
    Admissible A F ↔ Admissible A G :=
  eventually_congr ((Sharp.Interface.independent A.leaves he).mono fun _ h => h.2.1)

theorem sample_ae (h : Admissible A F) :
    ∀ᵐ t ∂dt T, ⇑(sample A F t) =ᵐ[(A.leaves t).P.μ] fun x => A.entries F (t,x) := by
  filter_upwards [h,sample_eq A F] with t ht he
  rw [he]
  exact Sharp.Interface.input_ae A.leaves _ ht

theorem joint : Sharp.Bands.Joint A.leaves := Heat.Parameter.slab_joint A

theorem sample_measurable (h : MeasurableField T F) :
    StronglyMeasurable[completed T] (fun t => (A.leaves t).read (a+b) (sample A F t)) := by
  simp only [sample,Sharp.Interface.read_input]
  exact (Sharp.Bands.continuous_fields (joint A)).completed_lists (chosen_borel h)

def output (F : SlabField a b) (j : ℕ) (t : Time T) : Lists (a+b) :=
  (A.leaves t).read (a+b) (Sharp.Bands.heat (A.leaves t) p j (sample A F t))

theorem measurable_output (h : MeasurableField T F) (j : ℕ) :
    StronglyMeasurable[completed T] (output p A F j) ∧
    Measurable[completed T,_] (fun t => Sharp.Bands.a (A.leaves t) p (sample A F t) j) := by
  obtain ⟨_,ho,ha⟩ := Sharp.Bands.supply A.time (joint A) Heat.Bands.Cutoff.standard j
    (p.h j) (sample_measurable A h)
  exact ⟨ho,by simpa only [Sharp.Bands.a,Sharp.Bands.heat_eq,ofReal_norm] using ha.ennreal_ofReal⟩

theorem measurable_dx (h : MeasurableField T F) (j : ℕ) :
    Measurable[completed T,_] (fun t => dx p (A.leaves t) (sample A F t) j) :=
  (measurable_output p A h j).1.enorm

theorem output_ae_measurable (h : MeasurableField T F) (j : ℕ) :
    AEStronglyMeasurable (extend (output p A F j)) (Sharp.time T) :=
  extend_measurable (measurable_output p A h j).1

end Curvature.Optical.Planar.Bands
