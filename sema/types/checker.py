"""Type-system checker facade (Sema Pass 2; composed from focused mixins)."""
from __future__ import annotations

from sema.forms.adapt import _AdaptMixin
from sema.forms.arguments import _ArgumentMixin
from sema.forms.closures import _ClosureMixin
from sema.names.constants import _ConstantMixin
from sema.types.fixed import _FixedMixin
from sema.forms.derived import _DerivedMixin
from sema.forms.functions import _FunctionMixin
from sema.forms.json import _JsonMixin
from sema.names.instances import _InstancesMixin
from sema.forms.keys import _KeyMixin
from sema.forms.loops import _LoopMixin
from sema.forms.methods import _MethodMixin
from sema.forms.patterns import _PatternMixin
from sema.forms.rewrite import _RewriteMixin
from sema.types.calls import _CallsMixin
from sema.types.decls import _DeclsMixin
from sema.types.exprs import ExpressionsMixin
from sema.types.parallel import _ParallelMixin
from sema.types.stmts import _StmtsMixin


class Checker(_AdaptMixin, _InstancesMixin, _RewriteMixin, _ConstantMixin, _ArgumentMixin, _ClosureMixin, _LoopMixin, _DerivedMixin, _JsonMixin, _FunctionMixin, _MethodMixin, _KeyMixin, _PatternMixin, _DeclsMixin, _FixedMixin, _StmtsMixin, ExpressionsMixin, _CallsMixin, _ParallelMixin):
    """Full Kaelo static type, exclusivity, contract, and concurrency checker."""
    pass
