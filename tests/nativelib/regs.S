	.text
	.globl	nl_call_checked
	.type	nl_call_checked, @function
nl_call_checked:
	push	%rbx
	push	%rbp
	push	%r12
	push	%r13
	push	%r14
	push	%r15
	sub	$40, %rsp
	mov	%rdi, %rax
	mov	%rsi, %r10
	mov	48(%r10), %rcx
	mov	%rcx, 0(%rsp)
	mov	56(%r10), %rcx
	mov	%rcx, 8(%rsp)
	stmxcsr	16(%rsp)
	fnstcw	20(%rsp)
	mov	0(%r10), %rdi
	mov	8(%r10), %rsi
	mov	16(%r10), %rdx
	mov	24(%r10), %rcx
	mov	32(%r10), %r8
	mov	40(%r10), %r9
	movabs	$0x1111111111111111, %rbx
	movabs	$0x2222222222222222, %rbp
	movabs	$0x3333333333333333, %r12
	movabs	$0x4444444444444444, %r13
	movabs	$0x5555555555555555, %r14
	movabs	$0x6666666666666666, %r15
	call	*%rax
	xor	%edx, %edx
	movabs	$0x1111111111111111, %rcx
	cmp	%rcx, %rbx
	je	1f
	or	$0x1, %edx
1:	movabs	$0x2222222222222222, %rcx
	cmp	%rcx, %rbp
	je	1f
	or	$0x2, %edx
1:	movabs	$0x3333333333333333, %rcx
	cmp	%rcx, %r12
	je	1f
	or	$0x4, %edx
1:	movabs	$0x4444444444444444, %rcx
	cmp	%rcx, %r13
	je	1f
	or	$0x8, %edx
1:	movabs	$0x5555555555555555, %rcx
	cmp	%rcx, %r14
	je	1f
	or	$0x10, %edx
1:	movabs	$0x6666666666666666, %rcx
	cmp	%rcx, %r15
	je	1f
	or	$0x20, %edx
1:	stmxcsr	24(%rsp)
	mov	24(%rsp), %ecx
	xor	16(%rsp), %ecx
	test	$0xffc0, %ecx
	je	1f
	or	$0x40, %edx
1:	fnstcw	28(%rsp)
	mov	28(%rsp), %cx
	cmp	20(%rsp), %cx
	je	1f
	or	$0x80, %edx
1:	pushfq
	pop	%rcx
	test	$0x400, %ecx
	je	1f
	or	$0x100, %edx
1:	cld
	ldmxcsr	16(%rsp)
	fldcw	20(%rsp)
	mov	%rdx, nl_mask(%rip)
	add	$40, %rsp
	pop	%r15
	pop	%r14
	pop	%r13
	pop	%r12
	pop	%rbp
	pop	%rbx
	ret
	.size	nl_call_checked, .-nl_call_checked
	.bss
	.p2align 3
	.globl	nl_mask
nl_mask:
	.quad	0
	.section	.note.GNU-stack,"",@progbits
