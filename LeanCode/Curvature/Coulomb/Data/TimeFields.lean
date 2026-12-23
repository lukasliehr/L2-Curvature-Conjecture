import Curvature.Coulomb.Data.LeafSplitting
import Curvature.Optical.RayVariation.Mixed

/-!
# Fields on the leaves and their time derivatives

For `st:fd042-1:transport-bounds`, `st:fd042-1:connection-variation` and
`st:fd042-1:fixed-energy`. A dot differentiates the coordinate components in the fixed labels. A
field evaluated on moving vectors satisfies the product rule, with one term for each slot.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Function Bundle
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X)
open Optical
open Optical.NormalData (Event)
open CoordinateDensity (form)
open Sobolev (axis)

local notation "I" => 𝓘(ℝ, X)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {i : ℕ}

section Entries

variable {U W : Field X V i} {x : X}

/-- The axes in the slots given by a tuple. -/
def tupleAxis (K : Fin i → Fin 3) : Fin i → X := fun k => axis (K k)

/-- A field is determined by its entries. -/
theorem field_sum (U : Field X V i) (x : X) (w : Fin i → X) :
    U x w = ∑ K : Fin i → Fin 3, (∏ k, w k (K k)) • U x (tupleAxis K) := by
  have hw : w = fun k => ∑ j, w k j • (axis j : X) := funext fun k => (sum_axis (w k)).symm
  conv_lhs => rw [hw]
  refine ((U x).map_sum (fun k j => w k j • (axis j : X))).trans ?_
  exact Finset.sum_congr rfl fun K _ => (U x).map_smul_univ (fun k => w k (K k)) (tupleAxis K)

theorem field_ext (h : ∀ K, U x (tupleAxis K) = W x (tupleAxis K)) :
    U x = W x := by
  refine MultilinearMap.ext fun w => ?_
  rw [field_sum U x w,field_sum W x w]
  exact Finset.sum_congr rfl fun K _ => by rw [h K]

/-- The field with given entries. -/
def ofEntries (a : (Fin i → Fin 3) → X → V) : Field X V i := fun x =>
  ∑ K : Fin i → Fin 3, ((MultilinearMap.mkPiAlgebra ℝ (Fin i) ℝ).compLinearMap fun k =>
    (EuclideanSpace.proj (K k) : X →L[ℝ] ℝ).toLinearMap).smulRight (a K x)

theorem ofEntries_apply (a : (Fin i → Fin 3) → X → V) (x : X) (w : Fin i → X) :
    ofEntries a x w = ∑ K : Fin i → Fin 3, (∏ k, w k (K k)) • a K x := by
  rw [ofEntries,_root_.sum_apply]
  rfl

theorem prod_axis (K L : Fin i → Fin 3) :
    ∏ k, (tupleAxis K k) (L k) = if L = K then (1:ℝ) else 0 := by
  have h (k : Fin i) : (tupleAxis K k) (L k) = if L k = K k then (1:ℝ) else 0 := by
    simp [tupleAxis,axis]
  simp only [h,Finset.prod_ite_zero,Finset.prod_const_one,Finset.mem_univ,true_implies,
    funext_iff]

@[simp] theorem ofEntries_axis (a : (Fin i → Fin 3) → X → V) (x : X) (K : Fin i → Fin 3) :
    ofEntries a x (tupleAxis K) = a K x := by
  rw [ofEntries_apply]
  simp only [prod_axis,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]

/-- A field with smooth entries is smooth. -/
theorem smooth_of_entries (h : ∀ K, ContDiff ℝ ∞ fun x => U x (tupleAxis K)) :
    Smooth U := by
  refine ⟨fun W _ ho Y hY p hp => contMDiffWithinAt_section.mpr ?_⟩
  have hy (k : Fin i) : ContDiffOn ℝ ∞ (fun x : X => Y k x : X → X) W :=
    (contMDiffOn_vectorSpace_iff_contDiffOn (V := fun x : X => Y k x)).mp (hY k)
  have hs : ContDiffOn ℝ ∞ (fun x => ∑ K : Fin i → Fin 3,
      (∏ k, (EuclideanSpace.proj (K k) : X →L[ℝ] ℝ) (Y k x)) • U x (tupleAxis K)) W :=
    ContDiffOn.sum fun K _ => (contDiffOn_prod fun k _ =>
      (EuclideanSpace.proj (K k) : X →L[ℝ] ℝ).contDiff.comp_contDiffOn (hy k)).smul
        (h K).contDiffOn
  exact ((hs.congr fun x _ => field_sum U x fun k => Y k x).contMDiffOn) p hp

theorem Smooth.entry (h : Smooth U) (w : Fin i → X) : ContDiff ℝ ∞ fun x => U x w := by
  have hc (k : Fin i) : SmoothOn (fun _ : X => w k) univ :=
    (contMDiffOn_vectorSpace_iff_contDiffOn (V := fun _ : X => w k)).mpr contDiffOn_const
  exact contDiffOn_univ.mp (contMDiffOn_iff_contDiffOn.mp (h.eval_smooth isOpen_univ hc))

/-- The covariant derivative in the coordinates of `ℝ³`, on fixed vectors. -/
theorem cov_cartesian {g : BilinearField I X} (hg : IsRiemannian I g) (hU : Smooth U) (x u : X)
    (w : Fin i → X) : cov hg.toSmoothMetric U x (Fin.cons u w) =
      fderiv ℝ (fun y => U y w) x u -
        ∑ j, U x (update w j (Chart.christoffel (form g) x u (w j))) := by
  have hc (k : Fin i) : SmoothOn (fun _ : X => w k) univ :=
    (contMDiffOn_vectorSpace_iff_contDiffOn (V := fun _ : X => w k)).mpr contDiffOn_const
  have hd (j : Fin i) : hg.toSmoothMetric.vectorDerivative (fun _ : X => w j) x u =
      Chart.christoffel (form g) x u (w j) := by
    refine (vectorDerivative_cartesian hg (V := fun _ : X => w j) contDiff_const x u).trans ?_
    rw [fderiv_fun_const]
    exact zero_add _
  refine (hU.cov_along hg.toSmoothMetric isOpen_univ (mem_univ x) u hc).trans ?_
  refine congrArg₂ (· - ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)
  · rw [mvfderiv,mfderiv_eq_fderiv]
    rfl
  · exact congrArg (fun z : X => U x (update w j z)) (hd j)

end Entries

/-- Fields on the leaves with smooth components on the slab. -/
def SmoothFields (S : Set ℝ) (G : ℝ → Field X V i) : Prop :=
  ∀ K, Slab.Smooth S fun z : Event => G z.1 z.2 (tupleAxis K)

section Slab

variable {S : Set ℝ} {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- A smooth function of a smooth map on the slab. -/
theorem slab_comp {f : Event → F} {a : F → F'} (hf : Slab.Smooth S f) (ha : ContDiff ℝ ∞ a) :
    Slab.Smooth S fun z => a (f z) := fun z hz =>
  (hf z hz).postcomp (a := a) hz isOpen_univ (mem_univ _) ha.contDiffOn

theorem slab_pair {f : Event → F} {g : Event → F'} (hf : Slab.Smooth S f)
    (hg : Slab.Smooth S g) : Slab.Smooth S fun z => (f z,g z) := NormalizedPhase.smooth_pair hf hg

theorem slab_pi {κ : Type*} [Fintype κ] {f : κ → Event → F} (hf : ∀ k, Slab.Smooth S (f k)) :
    Slab.Smooth S fun z k => f k z := by
  intro z hz
  choose A g ho ha hg he using fun k => Slab.germ_iff.mp (hf k z hz)
  exact Slab.germ_iff.mpr ⟨⋂ k, A k,fun y k => g k y,isOpen_iInter_of_finite ho,
    mem_iInter.mpr ha,contDiffOn_pi.mpr fun k => (hg k).mono (iInter_subset _ k),
    fun y hy => funext fun k => he k ⟨hy.1,mem_iInter.mp hy.2 k⟩⟩

theorem slab_spatial {f : Event → F} (hf : Slab.Smooth S f) (u : X) :
    Slab.Smooth S fun z : Event => fderiv ℝ (fun y => f (z.1,y)) z.2 u :=
  slab_comp (a := fun L : X →L[ℝ] F => L u) (f := Parabolic.spatialDeriv f)
    (fun z hz => (hf z hz).spatial) (contDiff_id.clm_apply contDiff_const)

/-- Smooth fields on smooth moving vectors. -/
theorem SmoothFields.eval_moving {G : ℝ → Field X V i} (hG : SmoothFields S G)
    {W : Fin i → Event → X} (hW : ∀ j, Slab.Smooth S (W j)) :
    Slab.Smooth S fun z : Event => G z.1 z.2 fun j => W j z := by
  let F : Event → (Fin i → Fin 3) → V := fun z K => G z.1 z.2 (tupleAxis K)
  have h := slab_comp (slab_pair (slab_pi (f := fun K z => F z K) hG) (slab_pi hW))
    (a := fun v : ((Fin i → Fin 3) → V) × (Fin i → X) => ∑ K, (∏ k, v.2 k (K k)) • v.1 K)
    (ContDiff.sum fun K _ => (contDiff_prod fun k _ =>
      (EuclideanSpace.proj (K k) : X →L[ℝ] ℝ).contDiff.comp
        ((contDiff_apply ℝ X k).comp contDiff_snd)).smul
          ((contDiff_apply ℝ V K).comp contDiff_fst))
  exact fun z hz => (h z hz).congr (Eventually.of_forall fun y =>
    (field_sum (G y.1) y.2 fun j => W j y).symm)

end Slab

section Time

variable {S : Set ℝ} {t : ℝ} {x : X}

/-- The product rule for a field on moving vectors. -/
theorem hasDeriv_moving {G : ℝ → Field X V i} {D : Field X V i} {w : Fin i → ℝ → X}
    {w' : Fin i → X}
    (hG : ∀ K, HasDerivWithinAt (fun s => G s x (tupleAxis K)) (D x (tupleAxis K)) S t)
    (hw : ∀ j, HasDerivWithinAt (w j) (w' j) S t) :
    HasDerivWithinAt (fun s => G s x fun j => w j s)
      (D x (fun j => w j t) + ∑ j, G t x (update (fun j => w j t) j (w' j))) S t := by
  have hc (j : Fin i) (a : Fin 3) : HasDerivWithinAt (fun s => w j s a) (w' j a) S t :=
    (EuclideanSpace.proj a : X →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hw j)
  have hs := HasDerivWithinAt.fun_sum (u := Finset.univ) fun (K : Fin i → Fin 3) _ =>
    (HasDerivWithinAt.fun_finsetProd (u := Finset.univ) fun k _ => hc k (K k)).smul (hG K)
  have he : (fun s => G s x fun j => w j s) = fun s => ∑ K : Fin i → Fin 3,
      (∏ k, w k s (K k)) • G s x (tupleAxis K) := funext fun s => field_sum _ _ _
  rw [he]
  refine hs.congr_deriv ?_
  rw [Finset.sum_add_distrib,← field_sum]
  refine congrArg (D x (fun j => w j t) + ·) ?_
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Eq.trans ?_ (field_sum (G t) x (update (fun j => w j t) j (w' j))).symm
  refine Finset.sum_congr rfl fun K _ => ?_
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),update_self,smul_eq_mul,mul_comm]
  refine congrArg (w' j (K j) * ·) (Finset.prod_congr rfl fun k hk => ?_)
  rw [update_of_ne (Finset.ne_of_mem_erase hk)]

/-- The time derivative of the components of a field, one sided at the ends of S. -/
def dot (S : Set ℝ) (G : ℝ → Field X V i) (t : ℝ) : Field X V i :=
  ofEntries fun K x => derivWithin (fun s => G s x (tupleAxis K)) S t

theorem dot_axis (S : Set ℝ) (G : ℝ → Field X V i) (t : ℝ) (x : X) (K : Fin i → Fin 3) :
    dot S G t x (tupleAxis K) = derivWithin (fun s => G s x (tupleAxis K)) S t :=
  ofEntries_axis _ x K

variable {G : ℝ → Field X V i} (hG : SmoothFields S G)
include hG

theorem SmoothFields.slice (ht : t ∈ S) : Smooth (G t) :=
  smooth_of_entries fun K => (hG K).spatial ht

theorem SmoothFields.axis_deriv (ht : t ∈ S) (x : X) (K : Fin i → Fin 3) :
    HasDerivWithinAt (fun s => G s x (tupleAxis K)) (dot S G t x (tupleAxis K)) S t := by
  rw [dot_axis]
  exact (hG K).derivative ht x

/-- The product rule for a smooth family of fields on moving vectors. -/
theorem SmoothFields.moving (ht : t ∈ S) {w : Fin i → ℝ → X} {w' : Fin i → X}
    (hw : ∀ j, HasDerivWithinAt (w j) (w' j) S t) :
    HasDerivWithinAt (fun s => G s x fun j => w j s)
      (dot S G t x (fun j => w j t) + ∑ j, G t x (update (fun j => w j t) j (w' j))) S t :=
  hasDeriv_moving (fun K => hG.axis_deriv ht x K) hw

/-- The dot is the time derivative on every fixed tuple of vectors. -/
theorem SmoothFields.deriv (ht : t ∈ S) (x : X) (w : Fin i → X) :
    HasDerivWithinAt (fun s => G s x w) (dot S G t x w) S t := by
  refine (hG.moving ht (w := fun j _ => w j) (w' := fun _ => 0)
    fun j => hasDerivWithinAt_const t S (w j)).congr_deriv ?_
  refine (congrArg (dot S G t x w + ·) (Finset.sum_eq_zero fun j _ => ?_)).trans (add_zero _)
  exact (G t x).map_update_zero w j

/-- The components on fixed vectors are smooth on the slab. -/
theorem SmoothFields.eval (w : Fin i → X) : Slab.Smooth S fun z : Event => G z.1 z.2 w :=
  hG.eval_moving (W := fun j _ => w j) fun j _ _ =>
    ⟨univ,fun _ => w j,isOpen_univ,mem_univ _,contDiffOn_const,EventuallyEq.rfl⟩

/-- The spatial derivative of the components commutes with the dot. -/
theorem SmoothFields.space_deriv (ht : t ∈ S) (hu : UniqueDiffWithinAt ℝ S t) (x u : X)
    (w : Fin i → X) : HasDerivWithinAt (fun s => fderiv ℝ (fun y => G s y w) x u)
      (fderiv ℝ (fun y => dot S G t y w) x u) S t := by
  have h := Slab.Germ.deriv_spatial (hG.eval w (t,x) ⟨ht,mem_univ _⟩) ht hu
    (Eventually.of_forall fun y => hG.deriv ht y w)
  refine (h.clm_apply (hasDerivWithinAt_const t S u)).congr_deriv ?_
  simp only [map_zero,add_zero]

end Time

section Interval

variable {J : Time.Domain} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem time_unique (J : Time.Domain) : UniqueDiffOn ℝ J.carrier := by
  obtain ⟨a,ha,b,hb,h⟩ := J.proper
  exact Time.uniqueDiff J.connected ⟨a,ha,b,hb,h.ne⟩

/-- The one-sided time derivative of a smooth function on the slab is smooth on the slab. -/
theorem slab_deriv {f : Event → F} (hf : Slab.Smooth J.carrier f) :
    Slab.Smooth J.carrier fun z => derivWithin (fun s => f (s,z.2)) J.carrier z.1 := by
  intro z hz
  obtain ⟨U,g,ho,hU,hg,he⟩ := Slab.germ_iff.mp (hf z hz)
  refine Slab.germ_iff.mpr ⟨U,fun y => fderiv ℝ g y (1,0),ho,hU,
    (hg.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const,fun y hy => ?_⟩
  have hd := ((hg.contDiffAt (ho.mem_nhds hy.2)).differentiableAt (by simp)).hasFDerivAt
  have ha := (hasDerivAt_id' y.1).prodMk (hasDerivAt_const y.1 y.2)
  refine (HasDerivWithinAt.derivWithin ((hd.comp_hasDerivAt y.1 ha).hasDerivWithinAt
    |>.congr_of_eventuallyEq_of_mem ?_ hy.1.1) (time_unique J _ hy.1.1)).symm
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ha.continuousAt (ho.mem_nhds hy.2))] with r hr hr'
  exact (he ⟨⟨hr,mem_univ _⟩,hr'⟩).symm

/-- The dot of a smooth family is a smooth family. -/
theorem SmoothFields.dot_smooth {G : ℝ → Field X V i} (hG : SmoothFields J.carrier G) :
    SmoothFields J.carrier (dot J.carrier G) := fun K => by
  simp only [dot_axis]
  exact slab_deriv (hG K)

end Interval
end Curvature.Coulomb
